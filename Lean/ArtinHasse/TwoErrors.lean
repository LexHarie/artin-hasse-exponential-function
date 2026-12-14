module

public import ArtinHasse.Minor
public import ArtinHasse.Geometry

@[expose] public section

/-! The two-error bound for a rectangular approximation after applying
a fixed integral right inverse. All ranks of integer data are over ℚ. -/
noncomputable section
namespace ArtinHasse.Rank
open Matrix
open scoped Matrix.Norms.Frobenius

variable {m r s p q b : ℕ}

def realMat {ι κ : Type} (A : Matrix ι κ ℤ) : Matrix ι κ ℝ := A.map (Int.castRingHom ℝ)

lemma arithmetic (A C : Matrix (Fin s) (Fin s) ℤ) (L : ℤ) (hL : 0 < L)
    (hd : (realMat (A + L • C)).det ≠ 0) :
    (L:ℝ)^s ≤ (L:ℝ)^(rat A).rank * |(realMat (A + L • C)).det| := by
  let N := A + L • C
  have hc : (realMat N).det = (N.det:ℝ) := (RingHom.map_det (Int.castRingHom ℝ) N).symm
  change (realMat N).det ≠ 0 at hd
  rw [hc] at hd ⊢
  have hn : N.det ≠ 0 := by exact_mod_cast hd
  have dv : L^s ∣ L^(rat A).rank * N.det := by
    apply dvd_trans (pow_dvd_pow L (show s ≤ (rat A).rank + (s - (rat A).rank) by omega))
    rw [pow_add]
    exact mul_dvd_mul_left _ (det_dvd A C L)
  obtain ⟨k,hk⟩ := dv
  have hk0 : k ≠ 0 := by
    intro h
    rw [h,mul_zero] at hk
    exact (mul_ne_zero (pow_ne_zero _ hL.ne') hn) hk
  have hi : L^s ≤ L^(rat A).rank * |N.det| := by
    calc
      _ ≤ L^s * |k| := le_mul_of_one_le_right (by positivity) (Int.one_le_abs hk0)
      _ = |L^s * k| := by rw [abs_mul, abs_of_pos (pow_pos hL _)]
      _ = _ := by rw [← hk, abs_mul, abs_of_pos (pow_pos hL _)]
  exact_mod_cast hi

lemma minor_bound (hp : 1 < p) (T : Matrix (Fin m) (Fin m) ℝ)
    (A C : Matrix (Fin m) (Fin m) ℤ)
    (he : (p:ℝ)^b • T = realMat (A + (p:ℤ)^(q+b) • C))
    (f g : Fin s → Fin m) (h : (T.submatrix f g).det ≠ 0)
    {u : ℝ} (hu : 1 ≤ u) (hdet : |(T.submatrix f g).det| ≤ u^s) :
    (s:ℝ) * ((q:ℝ) - Real.logb p u) ≤ ((q:ℝ)+b) * (rat A).rank := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := zero_lt_one.trans hp'
  let L := (p:ℤ)^(q+b)
  have hL : 0 < L := by unfold L; positivity
  have eq : (realMat (A.submatrix f g + L • C.submatrix f g)).det =
      ((p:ℝ)^b)^s * (T.submatrix f g).det := by
    have hsub : realMat (A.submatrix f g + L • C.submatrix f g) =
        (p:ℝ)^b • T.submatrix f g := congrArg (fun B => B.submatrix f g) he.symm
    rw [hsub, det_smul, Fintype.card_fin]
  have nz : (realMat (A.submatrix f g + L • C.submatrix f g)).det ≠ 0 :=
    eq.symm ▸ mul_ne_zero (by positivity) h
  have lower := arithmetic _ _ _ hL nz
  rw [eq, abs_mul, abs_of_pos (show 0 < ((p:ℝ)^b)^s by positivity)] at lower
  have ld : (rat (A.submatrix f g)).rank ≤ (rat A).rank := restrict_rank (rat A) f g
  have lreal : (L:ℝ) = (p:ℝ)^(q+b) := by simp [L]
  rw [lreal] at lower
  have high : ((p:ℝ)^(q+b))^s ≤ ((p:ℝ)^(q+b))^(rat A).rank * (((p:ℝ)^b)^s * u^s) := by
    apply lower.trans
    exact mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ hp'.le) ld)
      (mul_le_mul_of_nonneg_left hdet (by positivity)) (by positivity) (by positivity)
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have lg := Real.logb_le_logb_of_le hp' (by positivity) high
  rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity)] at lg
  simp only [Real.logb_pow, Real.logb_self_eq_one hp', Nat.cast_add] at lg
  linarith

def factor (ε : ℝ) := 1 + ε / Real.sqrt (1-ε^2)

/-- Two-error rank bound after passing to the identity block. -/
theorem block_bound (hp : 1 < p) (hq : 0 < q)
    (A C : Matrix (Fin m) (Fin m) ℤ) (R : Matrix (Fin m) (Fin m) ℝ)
    (he : (p:ℝ)^b • (1-R) = realMat (A + (p:ℤ)^(q+b) • C))
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (hR : ‖R‖ ≤ ε * Real.sqrt m) :
    (1-ε^2)*m * (((q:ℝ) - Real.logb p (factor ε)) / (q+b)) ≤ (rat A).rank := by
  let T := 1-R
  have heps : 0 < 1-ε^2 := by nlinarith
  have hu : 1 ≤ factor ε := le_add_of_nonneg_right (by positivity)
  have hr : (1-ε^2)*m ≤ (T.rank:ℝ) := by
    have hc := kernel_cost T R rfl
    have hr' := pow_le_pow_left₀ (norm_nonneg _) hR 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hr'
    linarith
  have hqb : 0 < (q:ℝ)+b := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hqb, mul_comm _ ((q:ℝ)+b)]
  by_cases hx : (q:ℝ) - Real.logb p (factor ε) ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans (by positivity)
  by_cases hm : m = 0
  · simp [hm]; positivity
  have hs : 0 < T.rank := by
    have ht : (0:ℝ) < T.rank := lt_of_lt_of_le (by positivity) hr
    exact_mod_cast ht
  obtain ⟨f,g,hf,hg,hd⟩ := rank_minor T rfl
  have hu' : ‖T.submatrix f g‖ ≤ factor ε * Real.sqrt T.rank := by
    have hb : Real.sqrt m ≤ Real.sqrt T.rank / Real.sqrt (1-ε^2) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr heps), mul_comm, ← Real.sqrt_mul heps.le]
      exact Real.sqrt_le_sqrt hr
    calc
      _ ≤ ‖(1 : Matrix (Fin m) (Fin m) ℝ).submatrix f g‖ + ‖R.submatrix f g‖ :=
        norm_sub_le _ _
      _ ≤ Real.sqrt T.rank + ε * Real.sqrt m :=
        add_le_add (identity_minor f hg) ((frob_minor R hf hg).trans hR)
      _ ≤ Real.sqrt T.rank + ε * (Real.sqrt T.rank / Real.sqrt (1-ε^2)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hb h0)
      _ = _ := by unfold factor; ring
  exact (mul_le_mul_of_nonneg_right hr (not_le.mp hx).le).trans
    (minor_bound hp T A C he f g hd hu (det_le _ hs (by linarith) hu'))


lemma real_mul (A : Matrix (Fin m) (Fin r) ℤ) (B : Matrix (Fin r) (Fin s) ℤ) :
    realMat (A*B) = realMat A * realMat B := by
  ext i j
  simp [realMat, Matrix.mul_apply]

lemma real_add (A B : Matrix (Fin m) (Fin r) ℤ) :
    realMat (A+B) = realMat A + realMat B := by
  ext i j
  simp [realMat]

lemma real_scale (A : Matrix (Fin m) (Fin r) ℤ) (p k : ℕ) :
    realMat ((p:ℤ)^k • A) = (p:ℝ)^k • realMat A := by
  ext i j
  change (((p:ℤ)^k * A i j : ℤ):ℝ) = (p:ℝ)^k * (A i j : ℝ)
  push_cast
  rfl

lemma rat_mul (A : Matrix (Fin m) (Fin r) ℤ) (B : Matrix (Fin r) (Fin s) ℤ) :
    rat (A*B) = rat A * rat B := by
  ext i j
  simp [rat, Matrix.mul_apply]

/-- Proposition 13.1. The approximation is Z = p^(-b) A, so the conclusion
is expressed using its rational rank after clearing the common denominator.
The equation for W is also written after clearing denominators. -/
theorem two_error_rank (hp : 1 < p) (hq : 0 < q)
    (W A G : Matrix (Fin m) (Fin r) ℤ) (D : Matrix (Fin r) (Fin m) ℤ)
    (H : Matrix (Fin m) (Fin m) ℤ) (R : Matrix (Fin m) (Fin r) ℝ)
    (hinv : W * D = 1 + (p:ℤ)^q • H)
    (he : (p:ℝ)^b • realMat W = realMat A + (p:ℝ)^(q+b) • realMat G + (p:ℝ)^b • R)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (hR : ‖R * realMat D‖ ≤ ε * Real.sqrt m) :
    (1-ε^2)*m * (((q:ℝ) - Real.logb p (factor ε)) / (q+b)) ≤ (rat A).rank := by
  have hd := congrArg (fun B => B * realMat D) he
  have hone : realMat (1 : Matrix (Fin m) (Fin m) ℤ) = 1 := by
    exact (Int.castRingHom ℝ).mapMatrix.map_one
  rw [Matrix.smul_mul, ← real_mul, hinv, real_add, hone, real_scale,
    Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    smul_add, smul_smul, mul_comm ((p:ℝ)^b), ← pow_add] at hd
  have hb : (p:ℝ)^b • (1 - R * realMat D) =
      realMat (A * D + (p:ℤ)^(q+b) • (G * D - H)) := by
    have hsub : realMat (G * D - H) = realMat (G*D) - realMat H := by
      ext i j
      simp [realMat]
    rw [real_add, real_scale, hsub, real_mul, real_mul, smul_sub, smul_sub]
    exact sub_eq_iff_eq_add.mpr (by
      exact (eq_sub_iff_add_eq.mpr hd).trans (by abel))
  apply le_trans (block_bound hp hq _ _ _ hb h0 h1 hR)
  rw [rat_mul]
  exact Nat.cast_le.mpr (Matrix.rank_mul_le_left _ _)

/-- Numerical consequence of the exact inequality. No floating point
approximation is needed to distinguish 47 from 48. -/
theorem rank_48 {d : ℕ}
    (h : (1-(1/4:ℝ)^2)*64 * ((16 - Real.logb 2 (factor (1/4))) / (16+4)) ≤ (d:ℝ)) :
    48 ≤ d := by
  have hpos : 0 < factor (1/4) := by unfold factor; positivity
  have ht : factor (1/4)^3 < 2 := by
    have he' : Real.sqrt (1-(1/4:ℝ)^2) ≥ 27/28 := by
      rw [ge_iff_le, Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hu : factor (1/4) ≤ 1 + (7:ℝ)/27 := by
      unfold factor
      apply add_le_add le_rfl
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      linarith
    exact (pow_le_pow_left₀ hpos.le hu 3).trans_lt (by norm_num)
  have hl := Real.logb_lt_logb (show (1:ℝ) < 2 by norm_num) (by positivity) ht
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hl
  have hh : (47:ℝ) < d := by push_cast at hl; linarith
  exact_mod_cast (show 47 < d by exact_mod_cast hh)

end ArtinHasse.Rank
