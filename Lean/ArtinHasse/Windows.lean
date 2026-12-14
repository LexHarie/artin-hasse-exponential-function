module
public import ArtinHasse.TwoErrors

@[expose] public section
noncomputable section
namespace ArtinHasse.Rank
open Matrix Module
open scoped Matrix.Norms.Frobenius
variable {K : Type} [Field K] {m r d : ℕ}

/-- All rows of the matrix obey the same order-d recurrence when read
from right to left, i.e. in chronological order. -/
def Recurrent (A : Matrix (Fin m) (Fin r) K) (d : ℕ) : Prop :=
  ∃ c : Fin d → K, ∀ j : Fin r, ∀ h : d ≤ j.val, ∀ i,
    A i j.rev = ∑ k : Fin d, c k * A i (Fin.rev ⟨j.val-d+k.val, by omega⟩)

theorem window_rank {A : Matrix (Fin m) (Fin r) K} (h : Recurrent A d) :
    A.rank ≤ d := by
  by_cases hd : d ≤ r
  · obtain ⟨c,hc⟩ := h
    let v (j : Fin r) := A.col j.rev
    let w (k : Fin d) := v (Fin.castLE hd k)
    let S := Submodule.span K (Set.range w)
    have hv (n : ℕ) (hn : n < r) : v ⟨n,hn⟩ ∈ S := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases hn' : n < d
        · exact Submodule.subset_span ⟨⟨n,hn'⟩,rfl⟩
        have hrec : v ⟨n,hn⟩ = ∑ k : Fin d, c k • v ⟨n-d+k.val, by omega⟩ := by
          funext i
          rw [Finset.sum_apply]
          exact hc ⟨n,hn⟩ (by change d ≤ n; omega) i
        rw [hrec]
        exact S.sum_mem fun k _ => S.smul_mem _ (ih _ (by omega) _)
    rw [rank_eq_finrank_span_cols]
    have hs : Submodule.span K (Set.range A.col) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      have hx : v j.rev ∈ S := hv _ _
      change A.col j ∈ S
      simpa only [v, Fin.rev_rev] using hx
    exact (Submodule.finrank_mono hs).trans
      ((finrank_range_le_card (R:=K) w).trans (Fintype.card_fin d).le)
  · exact A.rank_le_width.trans (by omega)

/-- The exact recurrence bound for a family of rows retained from a
nonsingular matrix. The determinant identity is a separate input here. -/
theorem exact_window_bound (M : Matrix (Fin r) (Fin r) K) (hM : M.det ≠ 0)
    (f : Fin m → Fin r) (hf : Function.Injective f) (h : Recurrent (M.submatrix f id) d) :
    m ≤ d := by
  have hi : LinearIndependent K (M.submatrix f id).row :=
    (linearIndependent_rows_of_det_ne_zero hM).comp f hf
  exact (Fintype.card_fin m).symm.le.trans (hi.rank_matrix.symm.le.trans (window_rank h))

/-- The numerical recurrence bound for the parameters in Section 13. -/
theorem recurrence_48 (hm : 64 ≤ m)
    (W A G : Matrix (Fin m) (Fin r) ℤ) (D : Matrix (Fin r) (Fin m) ℤ)
    (H : Matrix (Fin m) (Fin m) ℤ) (R : Matrix (Fin m) (Fin r) ℝ)
    (hinv : W * D = 1 + (2:ℤ)^16 • H)
    (he : (2:ℝ)^4 • realMat W = realMat A + (2:ℝ)^(16+4:ℕ) • realMat G + (2:ℝ)^4 • R)
    (hR : ‖R * realMat D‖ ≤ (1/4:ℝ) * Real.sqrt m)
    (h : Recurrent (rat A) d) : 48 ≤ d := by
  have ht := two_error_rank (p:=2) (q:=16) (b:=4) (by decide) (by decide) W A G D H R
    hinv he (ε:=1/4) (by norm_num) (by norm_num) hR
  apply le_trans _ (window_rank h)
  apply rank_48
  push_cast at ht
  let w := ((16:ℝ) - Real.logb 2 (factor (1/4))) / (16+4)
  have h64 : (64:ℝ) ≤ m := by exact_mod_cast hm
  by_cases hw : 0 ≤ w
  · exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h64 (by norm_num : (0:ℝ) ≤ 1-(1/4:ℝ)^2)) hw) ht
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge hw))
      (Nat.cast_nonneg _)

end ArtinHasse.Rank
