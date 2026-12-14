module

public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! The real part of the two-error matrix bound. We use the Frobenius
norm throughout. Bessel's inequality controls the lost rank, and the
Euclidean volume form controls the determinant of a chosen minor. -/
noncomputable section
namespace ArtinHasse.Rank
open Matrix Module WithLp
open scoped Matrix.Norms.Frobenius
variable {m s : ℕ}

lemma frob_sq (A : Matrix (Fin m) (Fin s) ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j)^2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp [Real.norm_eq_abs]
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

lemma sum_sub {n : ℕ} (f : Fin s → Fin n) (hf : Function.Injective f)
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i, a (f i)) ≤ ∑ i, a i := by
  rw [← Finset.sum_image (f:=a) (g:=f) hf.injOn]
  exact Finset.sum_le_univ_sum_of_nonneg ha

lemma frob_minor (A : Matrix (Fin m) (Fin m) ℝ)
    {f g : Fin s → Fin m} (hf : Function.Injective f) (hg : Function.Injective g) :
    ‖A.submatrix f g‖ ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), frob_sq, frob_sq]
  refine le_trans ?_ (sum_sub f hf (fun i => ∑ j, (A i j)^2) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact Finset.sum_le_sum fun i _ => sum_sub g hg (fun j => (A (f i) j)^2) (by intros; positivity)

lemma identity_minor (f : Fin s → Fin m) {g : Fin s → Fin m} (hg : Function.Injective g) :
    ‖(1 : Matrix (Fin m) (Fin m) ℝ).submatrix f g‖ ≤ Real.sqrt s := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), frob_sq, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ i : Fin s, ∑ j : Fin m, ((1 : Matrix (Fin m) (Fin m) ℝ) (f i) j)^2 :=
      Finset.sum_le_sum fun i _ => sum_sub g hg
        (fun j => ((1 : Matrix (Fin m) (Fin m) ℝ) (f i) j)^2) (fun _ => sq_nonneg _)
    _ = s := by simp [Matrix.one_apply]

theorem kernel_cost (T R : Matrix (Fin m) (Fin m) ℝ) (h : T = 1 - R) :
    (m:ℝ) ≤ T.rank + ‖R‖^2 := by
  let V := LinearMap.ker (Matrix.toEuclideanLin T)
  let e := stdOrthonormalBasis ℝ V
  let v := V.subtypeₗᵢ ∘ e
  have hv : Orthonormal ℝ v := e.orthonormal.comp_linearIsometry _
  have hfix (i : Fin (finrank ℝ V)) : R *ᵥ (ofLp (v i)) = ofLp (v i) := by
    have hz : Matrix.toEuclideanLin T (v i) = 0 := (e i).property
    have h0 := congrArg ofLp hz
    change T *ᵥ (ofLp (v i)) = 0 at h0
    rw [h, Matrix.sub_mulVec, Matrix.one_mulVec] at h0
    exact (sub_eq_zero.mp h0).symm
  have cost : (finrank ℝ V : ℝ) ≤ ‖R‖^2 := by
    rw [frob_sq]
    calc
      _ = ∑ i, ‖v i‖^2 := by simp [hv.1]
      _ = ∑ i, ∑ j, ‖inner ℝ (v i) (toLp 2 (R j))‖^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [EuclideanSpace.real_norm_sq_eq]
        apply Finset.sum_congr rfl
        intro j _
        have eq : inner ℝ (v i) (toLp 2 (R j)) = v i j := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toLp, star_trivial]
          exact congrFun (hfix i) j
        rw [eq, Real.norm_eq_abs, sq_abs]
      _ ≤ _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro j _
        have hh := hv.sum_inner_products_le (toLp 2 (R j)) (s:=Finset.univ)
        rw [EuclideanSpace.real_norm_sq_eq] at hh
        exact hh
  have hr : T.rank + finrank ℝ V = m := by
    rw [rank_eq_finrank_range_toLin T (EuclideanSpace.basisFun _ ℝ).toBasis
        (EuclideanSpace.basisFun _ ℝ).toBasis, ← Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin T)).trans
      finrank_euclideanSpace_fin
  have hr' : (T.rank:ℝ) + finrank ℝ V = m := by exact_mod_cast hr
  linarith

lemma hadamard (A : Matrix (Fin s) (Fin s) ℝ) :
    |A.det| ≤ ∏ i, ‖toLp 2 (A i)‖ := by
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin s)) = s) := ⟨finrank_euclideanSpace_fin⟩
  let e := EuclideanSpace.basisFun (Fin s) ℝ
  let v (i : Fin s) : EuclideanSpace ℝ (Fin s) := toLp 2 (A i)
  have h := e.toBasis.orientation.abs_volumeForm_apply_le v
  rw [Orientation.volumeForm_robust' _ e, Basis.det_apply] at h
  have he : e.toBasis.toMatrix v = A.transpose := by
    ext i j
    rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    exact EuclideanSpace.basisFun_repr _ _ _ _
  rwa [he, det_transpose] at h

lemma det_le (A : Matrix (Fin s) (Fin s) ℝ) (hs : 0 < s) {u : ℝ} (hu : 0 ≤ u)
    (ha : ‖A‖ ≤ u * Real.sqrt s) : |A.det| ≤ u^s := by
  let z (i : Fin s) := ‖toLp 2 (A i)‖^2
  have hsum : (∑ i, z i) = ‖A‖^2 := by
    rw [frob_sq]
    exact Finset.sum_congr rfl (fun i _ => EuclideanSpace.real_norm_sq_eq _)
  have hk : 0 < (s:ℝ) := by exact_mod_cast hs
  have ag := Real.geom_mean_le_arith_mean Finset.univ (fun _ => (1:ℝ)) z
    (by intros; exact zero_le_one) (by simpa using hk) (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, hsum] at ag
  have hm : ‖A‖^2 / (s:ℝ) ≤ u^2 := by
    rw [div_le_iff₀ hk]
    simpa [mul_pow, Real.sq_sqrt hk.le] using pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hp : 0 ≤ ∏ i, z i := Finset.prod_nonneg (fun _ _ => sq_nonneg _)
  have hb := pow_le_pow_left₀ (Real.rpow_nonneg hp _) (ag.trans hm) s
  rw [Real.rpow_inv_natCast_pow hp hs.ne', pow_right_comm] at hb
  refine (hadamard A).trans ?_
  rw [← sq_le_sq₀ (by positivity) (by positivity), ← Finset.prod_pow]
  exact hb

end ArtinHasse.Rank
