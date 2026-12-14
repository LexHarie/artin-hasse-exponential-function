module

public import ArtinHasse.Gap
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.PowerSeries.Exp

@[expose] public section

/-! Characteristic-zero construction and functional equation. We specify the
formal exponential by its initial value and its logarithmic derivative. -/
noncomputable section
namespace ArtinHasse
open PowerSeries

variable {K : Type*} [Field K] {p : ℕ}

/-- The Euler operator x d/dx. -/
def eul {K : Type*} [CommRing K] (F : PowerSeries K) : PowerSeries K := X * derivative (R := K) F

lemma eul_coeff (F : PowerSeries K) (n : ℕ) :
    coeff (R := K) n (eul F) = coeff (R := K) n F * (n : K) := by
  cases n with
  | zero => simp [eul]
  | succ n => simp [eul, coeff_succ_X_mul, coeff_derivative]

lemma mul_leading (A B : PowerSeries K) {n : ℕ}
    (h : ∀ i < n, coeff (R := K) i A = 0) :
    coeff (R := K) n (A*B) = coeff (R := K) n A * constantCoeff (R := K) B := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (n,0) (by simp)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨i,j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    change i+j=n at hij
    have hi : i < n := by
      by_contra h'
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    exact mul_eq_zero_of_left (h i hi) _

lemma lacunary_zero (hp : 2 ≤ p) : constantCoeff (R := K) (lacunary K p) = 0 := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply, lacunary, coeff_mk, ite_eq_right]
  rintro ⟨j,h⟩
  exact (pow_ne_zero j (by omega : p ≠ 0)) h

/-- The recursion ignores the constant term of the right factor. -/
def solveCoeff (A : PowerSeries K) : ℕ → K
  | 0 => 1
  | n+1 => (∑ i ∈ (Finset.range (n+1)).attach,
      solveCoeff A i.val * coeff (R := K) (n+1-i.val) A) / ((n+1 : ℕ) : K)
termination_by n => n
decreasing_by exact Finset.mem_range.mp i.property

def solution (A : PowerSeries K) := PowerSeries.mk (solveCoeff A)

lemma solution_zero (A : PowerSeries K) : constantCoeff (R := K) (solution A) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, solution, coeff_mk, solveCoeff]

lemma solution_eq [CharZero K] {A : PowerSeries K} (h : constantCoeff (R := K) A = 0) :
    eul (solution A) = solution A * A := by
  ext n
  rw [eul_coeff]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, h]
  | succ n =>
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
    simp only [Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
      h, mul_zero, add_zero, solution, coeff_mk]
    rw [solveCoeff, div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]
    exact Finset.sum_attach (Finset.range (n+1)) (fun i => solveCoeff A i * coeff (R := K) (n+1-i) A)

lemma unique_solution [CharZero K] {A F G : PowerSeries K}
    (ha : constantCoeff (R := K) A = 0) (h0 : constantCoeff (R := K) F = constantCoeff (R := K) G)
    (hf : eul F = F * A) (hg : eul G = G * A) : F = G := by
  apply sub_eq_zero.mp
  have hd : eul (F-G) = (F-G) * A := by
    rw [sub_mul, ← hf, ← hg]
    simp only [eul, map_sub, mul_sub]
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn, coeff_zero_eq_constantCoeff_apply, h0]
    have hh := congrArg (coeff (R := K) n) hd
    rw [eul_coeff, mul_leading (F-G) A ih, ha, mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_right (by exact_mod_cast hn)

/-- Artin--Hasse via the coefficient recursion in the paper. -/
def AH (K : Type*) [Field K] (p : ℕ) := solution (lacunary K p)

theorem AH_zero : constantCoeff (R := K) (AH K p) = 1 := solution_zero _

theorem AH_eq [CharZero K] (hp : 2 ≤ p) :
    eul (AH K p) = AH K p * lacunary K p := solution_eq (lacunary_zero hp)

theorem AH_not_rational [CharZero K] (hp : 2 ≤ p) :
    ¬ RationalAtZero (AH K p) := solution_not_rational hp _ AH_zero (AH_eq hp)

/-- Substitution x ↦ x^p, used with 0 < p. -/
def dilate (p : ℕ) (F : PowerSeries K) := PowerSeries.mk fun n =>
  if p ∣ n then coeff (R := K) (n/p) F else 0

lemma dilate_coeff (p n : ℕ) (F : PowerSeries K) :
    coeff (R := K) n (dilate p F) = if p ∣ n then coeff (R := K) (n/p) F else 0 := coeff_mk _ _

lemma dilate_zero (p : ℕ) (F : PowerSeries K) :
    constantCoeff (R := K) (dilate p F) = constantCoeff (R := K) F := by
  rw [← coeff_zero_eq_constantCoeff_apply, dilate_coeff, ite_eq_left (dvd_zero _),
    Nat.zero_div, coeff_zero_eq_constantCoeff_apply]

lemma dilate_trunc (hp : 0 < p) (F : PowerSeries K) (N : ℕ) :
    trunc N (dilate p F) = trunc N ((Polynomial.expand K p (trunc N F)) : PowerSeries K) := by
  ext n
  rw [coeff_trunc, coeff_trunc, Polynomial.coeff_coe, Polynomial.coeff_expand hp,
      coeff_trunc, dilate_coeff]
  split
  · rename_i hn
    rw [ite_eq_left (lt_of_le_of_lt (Nat.div_le_self n p) hn)]
  · rfl

lemma dilate_mul (hp : 0 < p) (F G : PowerSeries K) :
    dilate p (F*G) = dilate p F * dilate p G := by
  ext n
  rw [dilate_coeff]
  have hc : coeff (R := K) n (dilate p F * dilate p G) =
      coeff (R := K) n ((Polynomial.expand K p ((trunc (n+1) F) * (trunc (n+1) G))) :
        PowerSeries K) := by
    rw [map_mul (Polynomial.expand K p), Polynomial.coe_mul, ← coeff_coe_trunc_of_lt n.lt_succ_self,
      ← trunc_trunc_mul_trunc, dilate_trunc hp, dilate_trunc hp, trunc_trunc_mul_trunc,
      coeff_coe_trunc_of_lt n.lt_succ_self]
  rw [hc, Polynomial.coeff_coe, Polynomial.coeff_expand hp]
  have hn : n / p < n+1 := Nat.lt_succ_of_le (Nat.div_le_self n p)
  rw [← Polynomial.coeff_coe, Polynomial.coe_mul, ← coeff_coe_trunc_of_lt (f := F*G) hn,
    ← trunc_trunc_mul_trunc F G, coeff_coe_trunc_of_lt hn]

lemma dilate_eul (p : ℕ) (F : PowerSeries K) :
    eul (dilate p F) = C (R := K) (p:K) * dilate p (eul F) := by
  ext n
  rw [eul_coeff, coeff_C_mul, dilate_coeff, dilate_coeff, eul_coeff]
  split
  · rename_i h
    have he : (n:K) = (n/p:ℕ) * (p:K) := by rw [← Nat.cast_mul, Nat.div_mul_cancel h]
    rw [he]
    ring
  · simp

lemma dilate_lacunary (hp : 2 ≤ p) :
    dilate p (lacunary K p) = lacunary K p - X := by
  classical
  ext n
  rw [dilate_coeff, map_sub, coeff_X]
  by_cases hn : n = 1
  · subst n
    rw [ite_eq_right (show ¬ p ∣ 1 from fun h => by have := Nat.le_of_dvd Nat.one_pos h; omega),
      ite_eq_left rfl, show coeff (R := K) 1 (lacunary K p) = 1 by simpa using coeff_power (K:=K) p 0,
      sub_self]
  rw [ite_eq_right hn, sub_zero]
  have he : (∃ k : ℕ, p^k = n) ↔ p ∣ n ∧ ∃ k : ℕ, p^k = n/p := by
    constructor
    · rintro ⟨_|k, hk⟩
      · exact (hn (by simpa using hk.symm)).elim
      · rw [pow_succ'] at hk
        subst n
        exact ⟨dvd_mul_right _ _, k, (Nat.mul_div_cancel_left _ (by omega)).symm⟩
    · rintro ⟨hd,k,hk⟩
      exact ⟨k+1, by rw [pow_succ, hk, Nat.div_mul_cancel hd]⟩
  simp only [lacunary, coeff_mk, he]
  by_cases h : p ∣ n <;> simp [h]

lemma eul_mul (F G : PowerSeries K) :
    eul (F*G) = F * eul G + G * eul F := by
  simp only [eul, Derivation.leibniz, smul_eq_mul]
  ring

lemma eul_pow (hp : 0 < p) {F A : PowerSeries K} (h : eul F = F*A) :
    eul (F^p) = F^p * (C (R := K) (p : K) * A) := by
  unfold eul at *
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_natCast]
  calc
    _ = (p : PowerSeries K) * F^(p-1) * (X * derivative (R := K) F) := by ring
    _ = (F^(p-1)*F) * ((p : PowerSeries K) * A) := by rw [h]; ring
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hp]

variable [CharZero K]

/-- The ordinary formal exponential exp(-px). -/
def correction (K : Type*) [Field K] [CharZero K] (p : ℕ) : PowerSeries K :=
  mk fun n => (-(p:K))^n / (Nat.factorial n : K)

lemma correction_zero (p : ℕ) : constantCoeff (R := K) (correction K p) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, correction, coeff_mk]
  simp

lemma correction_eq (p : ℕ) :
    eul (correction K p) = correction K p * (-(C (R := K) (p:K) * X)) := by
  ext n
  rw [eul_coeff, mul_neg, ← mul_assoc, map_neg]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_mul_X, coeff_mul_C, correction, coeff_mk, coeff_mk,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have h : ((n+1 : ℕ):K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
    calc
      _ = - ((-(p:K))^n * (n.factorial:K)⁻¹ * (p:K)) *
            (((n+1:ℕ):K)⁻¹ * ((n+1:ℕ):K)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ h, mul_one]

/-- The full formal equation E(x^p) = E(x)^p exp(-px), without division. -/
theorem AH_functional (hp : 2 ≤ p) :
    dilate p (AH K p) = (AH K p)^p * correction K p := by
  have hpos : 0 < p := by omega
  apply unique_solution (A := C (R := K) (p:K) * (lacunary K p - X))
  · rw [map_mul, map_sub, lacunary_zero hp, constantCoeff_X, sub_zero, mul_zero]
  · rw [dilate_zero, AH_zero, map_mul, map_pow, AH_zero, correction_zero, one_pow, mul_one]
  · rw [dilate_eul p, AH_eq hp, dilate_mul hpos, dilate_lacunary hp]
    ring
  · rw [eul_mul, eul_pow hpos (AH_eq hp), correction_eq]
    ring

end ArtinHasse
