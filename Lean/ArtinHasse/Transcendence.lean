module

public import ArtinHasse.Series
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

/-! Characteristic-zero transcendence of the Artin–Hasse series.
We work over K[X], which gives the polynomial relation after clearing
denominators in K(X). The proof uses ordinary formal differentiation. -/
noncomputable section
namespace ArtinHasse
open PowerSeries

variable {K : Type*} [Field K] {p : ℕ}

lemma poly_map (P : Polynomial K) :
    algebraMap (Polynomial K) (PowerSeries K) P = (P : PowerSeries K) := by
  ext n
  rw [PowerSeries.algebraMap_apply', coeff_map]
  rfl

lemma dilate_poly (hp : 0 < p) (P : Polynomial K) :
    dilate p (P : PowerSeries K) = (Polynomial.expand K p P : PowerSeries K) := by
  ext n
  rw [dilate_coeff, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_expand hp]

def dilateHom (hp : 0 < p) : PowerSeries K →+* PowerSeries K where
  toFun := dilate p
  map_one' := by rw [← Polynomial.coe_one, dilate_poly hp, map_one]
  map_mul' := dilate_mul hp
  map_zero' := by rw [← Polynomial.coe_zero, dilate_poly hp, map_zero]
  map_add' := by
    intro F G
    ext n
    simp only [dilate_coeff, map_add]
    split <;> simp

lemma algebraic_dilate (hp : 0 < p) {F : PowerSeries K}
    (h : IsAlgebraic (Polynomial K) F) :
    IsAlgebraic (Polynomial K) (dilate p F) := by
  apply IsAlgebraic.ringHom_of_comp_eq (Polynomial.expand K p) (dilateHom hp) h
    (Polynomial.expand_injective hp)
  apply DFunLike.ext
  intro P
  change algebraMap (Polynomial K) (PowerSeries K) (Polynomial.expand K p P) =
    dilate p (algebraMap (Polynomial K) (PowerSeries K) P)
  rw [poly_map, poly_map, dilate_poly hp]

variable [CharZero K] {a : K} {Y : PowerSeries K}

/-- Action of D − ja on the coefficient of Y^i when Y' = aY. -/
def act (a : K) (j i : ℕ) (P : Polynomial K) :=
  Polynomial.derivative P + Polynomial.C (((i:K)-(j:K))*a) * P

lemma act_inj_zero (ha : a ≠ 0) {j i : ℕ} (hne : i ≠ j) (P : Polynomial K)
    (h : act a j i P = 0) : P = 0 := by
  have hh := congrArg (fun Q : Polynomial K => Q.coeff P.natDegree) h
  dsimp only [act] at hh
  rw [Polynomial.coeff_add, Polynomial.coeff_derivative,
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul, zero_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at hh
  by_contra hP
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne)) ha)
    (Polynomial.leadingCoeff_ne_zero.mpr hP)) hh

lemma derivative_exp_pow (hy : derivative (R := K) Y = C (R := K) a * Y) (i : ℕ) :
    derivative (R := K) (Y^i) = C (R := K) ((i:K)*a) * Y^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hy, ih, Nat.cast_succ,
      add_mul, one_mul, map_add]
    ring

lemma act_term (hy : derivative (R := K) Y = C (R := K) a * Y) (j i : ℕ) (P : Polynomial K) :
    derivative (R := K) ((P : PowerSeries K) * Y^i) - C (R := K) ((j:K)*a) * ((P : PowerSeries K)*Y^i) =
    (act a j i P : PowerSeries K) * Y^i := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_coe, derivative_exp_pow hy,
    act, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, sub_mul, map_sub]
  ring

lemma act_relation (hy : derivative (R := K) Y = C (R := K) a * Y) (j : ℕ)
    (s : Finset ℕ) (P : ℕ → Polynomial K)
    (h : ∑ i ∈ s, (P i : PowerSeries K) * Y^i = 0) :
    ∑ i ∈ s, (act a j i (P i) : PowerSeries K) * Y^i = 0 := by
  simp_rw [← act_term hy j]
  rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.mul_sum, h, map_zero, mul_zero, sub_zero]

lemma act_iterate_zero (ha : a ≠ 0) {j i : ℕ} (hne : i ≠ j) (P : Polynomial K)
    (t : ℕ) (h : (act a j i)^[t] P = 0) : P = 0 := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih (act_inj_zero ha hne _ h)

/-- Eliminate one summand at a time. The elimination operator eventually
annihilates the chosen polynomial and is injective on every other term. -/
theorem exp_independence (ha : a ≠ 0) (h0 : Y ≠ 0) (hy : derivative (R := K) Y = C (R := K) a * Y)
    (s : Finset ℕ) (P : ℕ → Polynomial K)
    (h : ∑ i ∈ s, (P i : PowerSeries K) * Y^i = 0) : ∀ i ∈ s, P i = 0 := by
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert j s hj ih =>
    let Q (t i : ℕ) := (act a j i)^[t] (P i)
    have rel (t : ℕ) : ∑ i ∈ insert j s, (Q t i : PowerSeries K) * Y^i = 0 := by
      induction t with
      | zero => exact h
      | succ t ht =>
        simp only [Q, Function.iterate_succ_apply']
        exact act_relation hy j _ (Q t) ht
    let m := (P j).natDegree + 1
    have kill : Q m j = 0 := by
      have hjj : act a j j = ⇑(Polynomial.derivative (R := K)) := by
        funext R
        simp [act]
      unfold Q
      rw [hjj]
      exact Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)
    have r := rel m
    rw [Finset.sum_insert hj, kill, Polynomial.coe_zero, zero_mul, zero_add] at r
    have rest (i : ℕ) (hi : i ∈ s) : P i = 0 :=
      act_iterate_zero ha (show i ≠ j by rintro rfl; contradiction) _ m (ih (Q m) r i hi)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · have hs : ∑ k ∈ s, (P k : PowerSeries K) * Y^k = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [rest k hk, Polynomial.coe_zero, zero_mul]
      rw [Finset.sum_insert hj, hs, add_zero] at h
      exact Polynomial.coe_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero _ h0))
    · exact rest i his

theorem exp_transcendental (ha : a ≠ 0) (h0 : Y ≠ 0) (hy : derivative (R := K) Y = C (R := K) a * Y) :
    Transcendental (Polynomial K) Y := by
  rintro ⟨P,hne,hroot⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hroot
  simp only [poly_map] at hroot
  obtain ⟨i,hi⟩ := Polynomial.support_nonempty.mpr hne
  exact Polynomial.mem_support_iff.mp hi (exp_independence ha h0 hy P.support P.coeff hroot i hi)

theorem correction_transcendental (hp : 0 < p) :
    Transcendental (Polynomial K) (correction K p) := by
  apply exp_transcendental (a := -(p : K))
  · exact neg_ne_zero.mpr (by exact_mod_cast hp.ne')
  · intro h
    have hz := correction_zero (K:=K) p
    rw [h, map_zero] at hz
    exact zero_ne_one hz
  · apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R:=K))
    rw [← eul, correction_eq, map_neg]
    ring

/-- No nonzero polynomial with coefficients in K[X] annihilates E.
Here K is any characteristic-zero field and the base p need only be ≥ 2. -/
theorem AH_transcendental (hp : 2 ≤ p) : Transcendental (Polynomial K) (AH K p) := by
  intro h
  have hpos : 0 < p := by omega
  have hd := algebraic_dilate hpos h
  rw [AH_functional hp] at hd
  have hn : AH K p ≠ 0 := by
    intro hz
    have h1 := AH_zero (K:=K) (p:=p)
    rw [hz, map_zero] at h1
    exact zero_ne_one h1
  have hd' : IsAlgebraic (Polynomial K) (AH K p ^ p) := h.pow p
  have hreg : (AH K p)^p ∈ nonZeroDivisors (PowerSeries K) :=
    mem_nonZeroDivisors_of_ne_zero (pow_ne_zero p hn)
  apply correction_transcendental (K:=K) hpos
  exact IsAlgebraic.of_mul (R:=Polynomial K) (y:=AH K p ^ p) (z:=correction K p)
    hreg hd' hd

end ArtinHasse
