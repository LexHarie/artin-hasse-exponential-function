module
public import ArtinHasse.Reduction
public import ArtinHasse.Windows
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section
noncomputable section
namespace ArtinHasse.Rank
open PowerSeries
variable {p : ℕ} [hp : Fact p.Prime]

/-- H contains just the terms of the lacunary series beyond X. -/
def tailP (p : ℕ) := lacunary (ZMod p) p - X

lemma tailP_support {n : ℕ} (h : coeff n (tailP p) ≠ 0) : p ∣ n ∧ p ≤ n := by
  classical
  have ho := hp.out.one_lt
  by_cases h1 : n = 1
  · subst n
    have hh : coeff 1 (lacunary (ZMod p) p) = 1 := by simpa using coeff_power (K:=ZMod p) p 0
    simp [tailP,hh] at h
  by_cases he : ∃ j : ℕ, p^j = n
  · obtain ⟨j,rfl⟩ := he
    have hj : j ≠ 0 := by rintro rfl; simp at h1
    exact ⟨dvd_pow_self _ hj, le_self_pow₀ hp.out.pos hj⟩
  · simp [tailP, lacunary, he, coeff_X, h1] at h

lemma first_coeff {n : ℕ} (hn : n < p) : coeff n (reducedAH p) ≠ 0 := by
  induction n with
  | zero => rw [coeff_zero_eq_constantCoeff_apply,reduced_zero]; exact one_ne_zero
  | succ n ih =>
    have hh : coeff (n+1) (reducedAH p * tailP p) = 0 := by
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨i,j⟩ hij
      rw [Finset.mem_antidiagonal] at hij
      change i+j=n+1 at hij
      have hz : coeff j (tailP p) = 0 := by
        by_contra h
        have := (tailP_support h).2
        omega
      exact mul_eq_zero_of_right _ hz
    rw [tailP,mul_sub,map_sub,coeff_succ_mul_X,← reduced_eq, ← eul, eul_coeff] at hh
    intro h
    rw [h,zero_mul,zero_sub, neg_eq_zero] at hh
    exact ih (by omega) hh

/-- At an index divisible by p, multiplication by H shifts the first
nonzero coefficient on that progression by exactly one step. -/
lemma shift (Q : PowerSeries (ZMod p)) (i : ℕ) (h : ∀ k < i, coeff (p*k) Q = 0) :
    coeff (p*(i+1)) (Q * tailP p) = coeff (p*i) Q := by
  have ho := hp.out.one_lt
  have hh : coeff p (tailP p) = 1 := by
    have hw := coeff_power (K:=ZMod p) p 1
    rw [pow_one] at hw
    simp [tailP,hw,coeff_X,show p ≠ 1 by omega]
  rw [coeff_mul, Finset.sum_eq_single_of_mem (p*i,p) (by simp [Nat.mul_succ])]
  · simp [hh]
  rintro ⟨a,b⟩ hab hne
  rw [Finset.mem_antidiagonal] at hab
  change a+b=p*(i+1) at hab
  change coeff a Q * coeff b (tailP p) = 0
  by_cases hb : coeff b (tailP p) = 0
  · rw [hb,mul_zero]
  obtain ⟨hdiv,hge⟩ := tailP_support hb
  have habp : p ∣ a+b := by rw [hab]; exact dvd_mul_right _ _
  have ha : p ∣ a := (Nat.dvd_add_iff_left hdiv).mpr habp
  obtain ⟨k,rfl⟩ := ha
  have hk : k < i := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
    rw [Nat.mul_succ] at hab
    by_contra! hn
    exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
  rw [h k hk,zero_mul]

def testP (p : ℕ) : ℕ → PowerSeries (ZMod p)
  | 0 => X
  | n+1 => eul (testP p n) + X * testP p n

lemma test_step (j n : ℕ) :
    coeff (p*n) (testP p (j+1) * reducedAH p) =
      -coeff (p*n) (testP p j * reducedAH p * tailP p) := by
  have he : eul (reducedAH p) = reducedAH p * lacunary (ZMod p) p := reduced_eq
  have heq : testP p (j+1) * reducedAH p =
      eul (testP p j * reducedAH p) - testP p j * reducedAH p * tailP p := by
    rw [testP,eul_mul,he,tailP]
    ring
  rw [heq,map_sub,eul_coeff,Nat.cast_mul,ZMod.natCast_self, zero_mul, mul_zero, zero_sub]

lemma first_on_progression (j : ℕ) :
    (∀ i ≤ j, coeff (p*i) (testP p j * reducedAH p) = 0) ∧
    coeff (p*(j+1)) (testP p j * reducedAH p) ≠ 0 := by
  induction j with
  | zero =>
    constructor
    · intro i hi
      simp [Nat.eq_zero_of_le_zero hi,testP]
    · have hh := coeff_succ_X_mul (p-1) (reducedAH p)
      rw [Nat.sub_add_cancel hp.out.pos] at hh
      rw [testP,Nat.mul_one,hh]
      exact first_coeff (by have := hp.out.pos; omega)
  | succ j ih =>
    constructor
    · rintro (_|i) hi
      · rw [test_step, Nat.mul_zero,coeff_zero_eq_constantCoeff_apply,map_mul,tailP,
          map_sub,lacunary_zero hp.out.two_le,constantCoeff_X,sub_zero,mul_zero,neg_zero]
      · rw [test_step, shift _ i (fun k hk => ih.1 k (by omega)), ih.1 i (by omega),neg_zero]
    · rw [test_step, shift _ (j+1) (fun k hk => ih.1 k (by omega))]
      exact neg_ne_zero.mpr ih.2

lemma test_bounds (j : ℕ) :
    coeff 0 (testP p j) = 0 ∧ (∀ n, j+1 < n → coeff n (testP p j) = 0) := by
  induction j with
  | zero =>
    rw [testP]
    refine ⟨by simp,fun n hn => ?_⟩
    simp [coeff_X, show n ≠ 1 by omega]
  | succ j ih =>
    rw [testP]
    constructor
    · simp [eul]
    · rintro (_|n) hn
      · omega
      rw [map_add,eul_coeff,coeff_succ_X_mul,ih.2 _ (by omega),ih.2 _ (by omega),zero_mul,zero_add]

lemma test_sum {r : ℕ} (j : Fin r) :
    testP p j.val = ∑ k : Fin r, C (coeff (k.val+1) (testP p j.val)) * X^(k.val+1) := by
  ext n
  rw [map_sum]
  simp only [coeff_C_mul, coeff_X_pow]
  rcases n with _|n
  · simp [(test_bounds j.val).1]
  by_cases hn : n < r
  · rw [Finset.sum_eq_single (⟨n,hn⟩ : Fin r)]
    · simp
    · intro i _ hi
      have hne : n ≠ i.val := by intro h; exact hi (Fin.ext h.symm)
      simp [hne]
    · simp
  rw [(test_bounds j.val).2 _ (by omega)]
  symm
  apply Finset.sum_eq_zero
  intro i _
  have hne : n ≠ i.val := by omega
  simp [hne]

/-- Entry (i,j) in zero-based indexing is u_{p(i+1)-(j+1)} with
the usual convention of zero for negative indices. -/
def coeffMatrix (p : ℕ) [Fact p.Prime] (r : ℕ) : Matrix (Fin r) (Fin r) (ZMod p) :=
  Matrix.of fun i j => coeff (p*(i.val+1)) (X^(j.val+1) * reducedAH p)

theorem coeffMatrix_det_ne_zero (p : ℕ) [Fact p.Prime] (r : ℕ) :
    (coeffMatrix p r).det ≠ 0 := by
  let B : Matrix (Fin r) (Fin r) (ZMod p) :=
    Matrix.of fun i j => coeff (i.val+1) (testP p j.val)
  have he (i j : Fin r) : (coeffMatrix p r * B) i j =
      coeff (p*(i.val+1)) (testP p j.val * reducedAH p) := by
    rw [test_sum j, Finset.sum_mul, map_sum, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_assoc,coeff_C_mul,mul_comm]
    rfl
  have ht : (coeffMatrix p r * B).IsLowerTriangular := by
    intro i j hij
    rw [he]
    exact (first_on_progression j.val).1 _ (show i.val < j.val from hij)
  have hd : (coeffMatrix p r * B).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ ht]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [he]
    exact (first_on_progression i.val).2
  rw [Matrix.det_mul] at hd
  exact left_ne_zero_of_mul hd

/-- A single recurrence for all coefficients from d through N-1. -/
def PrefixRec (p N d : ℕ) [Fact p.Prime] : Prop :=
  ∃ c : Fin d → ZMod p, ∀ n : ℕ, d ≤ n → n < N →
    coeff n (reducedAH p) = ∑ k : Fin d, c k * coeff (n-d+k.val) (reducedAH p)

/-- Corollary 12.2, for the analytic series after coefficientwise reduction. -/
theorem prefix_order {N d : ℕ} (h : PrefixRec p N d) :
    let r := N/p
    r - (r-1)/p ≤ d := by
  intro r
  let a := (r-1)/p
  let m := r-a
  let f : Fin m → Fin r := fun i => ⟨a+i.val, by have := i.isLt; unfold m at this; omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he : a+i.val = a+j.val := congrArg Fin.val hij
    exact Fin.ext (by omega)
  apply exact_window_bound _ (coeffMatrix_det_ne_zero p r) f hf
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  intro j hj i
  let t := p*((f i).val+1)
  have ht : r ≤ t := by
    have hdiv : (r-1)/p < (f i).val+1 := by change a < a+i.val+1; omega
    have hmul := (Nat.div_lt_iff_lt_mul hp.out.pos).mp hdiv
    rw [mul_comm] at hmul
    exact Nat.le_of_pred_lt hmul
  have hu : t ≤ N := (Nat.mul_le_mul_left p (show (f i).val+1 ≤ r from (f i).isLt)).trans
    (Nat.mul_div_le N p)
  have hv (l : Fin r) : coeffMatrix p r (f i) l.rev =
      coeff (t-r+l.val) (reducedAH p) := by
    rw [coeffMatrix,Matrix.of_apply,coeff_X_pow_mul',Fin.val_rev,
      ite_eq_left (show r-(l.val+1)+1 ≤ t by omega)]
    change coeff (t-(r-(l.val+1)+1)) _ = _
    rw [show t-(r-(l.val+1)+1) = t-r+l.val by omega]
  simp only [Matrix.submatrix_apply, id_eq,hv]
  rw [hc _ (by omega) (by omega)]
  apply Finset.sum_congr rfl
  intro k _
  rw [show t-r+j.val-d+k.val = t-r+(j.val-d+k.val) by omega]

theorem prefix_256 {d : ℕ} (h : PrefixRec 2 256 d) : 65 ≤ d := prefix_order h

end ArtinHasse.Rank
