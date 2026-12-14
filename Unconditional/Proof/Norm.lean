import ArtinHasse.TwoPlaces
import Mathlib

/-! Passage to the field norm in the proposed extension.
All embeddings are counted with multiplicity one, also at p. -/
open Finset Real
namespace AHProof
noncomputable section
variable {F : Type} [Field F] [NumberField F]

theorem conjugate_bound (L : Type) [NormedField L] [CharZero L] [IsAlgClosed L]
    (x : F) (B : ℝ) (h : ∀ σ : F →ₐ[ℚ] L, ‖σ x‖ ≤ exp B) :
    ‖algebraMap ℚ L (Algebra.norm ℚ x)‖ ≤ exp B ^ Module.finrank ℚ F := by
  classical
  rw [Algebra.norm_eq_prod_embeddings, norm_prod]
  apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (g:=fun _ => exp B)
    (fun i _ => h i)).trans
  rw [prod_const,card_univ,AlgHom.card]

theorem norm_obstruction (p : ℕ) [Fact p.Prime]
    (x : F) (hint : IsIntegral ℤ x) (A B : ℝ) (hgap : A+B < 0)
    (hr : ∀ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ ≤ exp A)
    (hp : ∀ σ : F →ₐ[ℚ] PadicComplex p, ‖σ x‖ ≤ exp B) : x = 0 := by
  by_contra hne
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hint)
  have hn0 : n ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hn
    exact (Algebra.norm_ne_zero_iff.mpr hne) hn.symm
  have h1 := conjugate_bound ℂ x A hr
  have h2 := conjugate_bound (PadicComplex p) x B hp
  rw [← hn] at h1 h2
  change ‖algebraMap ℚ ℂ (n:ℚ)‖ ≤ _ at h1
  change ‖algebraMap ℚ (PadicComplex p) (n:ℚ)‖ ≤ _ at h2
  have hR : ‖(n:ℝ)‖ ≤ exp A ^ Module.finrank ℚ F := by
    simpa only [map_intCast, Complex.norm_intCast, Real.norm_eq_abs] using h1
  have hP : ‖(n:ℚ_[p])‖ ≤ exp B ^ Module.finrank ℚ F := by
    have he : ‖(n:PadicComplex p)‖ = ‖(n:ℚ_[p])‖ := by
      simpa only [map_intCast,norm_one,mul_one] using
        (norm_algebraMap (PadicComplex p) (n:ℚ_[p]))
    rw [← he]
    simpa only [map_intCast] using h2
  have h3 := (ArtinHasse.Rank.product_lower p hn0).trans
    (mul_le_mul hR hP (norm_nonneg _) (by positivity))
  rw [← mul_pow,← exp_add,← Real.exp_nat_mul, Real.one_le_exp_iff] at h3
  have hd : (0:ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  exact h3.not_gt (mul_neg_of_pos_of_neg hd hgap)

theorem det_norm_obstruction (p : ℕ) [Fact p.Prime]
    {I : Type} [Fintype I] [DecidableEq I]
    (Z : Matrix I I F) (hint : ∀ i j, IsIntegral ℤ (Z i j))
    (A B : ℝ) (hgap : A+B < 0)
    (hr : ∀ σ : F →ₐ[ℚ] ℂ, ‖(Z.map σ).det‖ ≤ exp A)
    (hp : ∀ σ : F →ₐ[ℚ] PadicComplex p, ‖(Z.map σ).det‖ ≤ exp B) :
    Z.det = 0 := by
  apply norm_obstruction p Z.det (IsIntegral.det hint) A B hgap
  · intro σ
    rw [AlgHom.map_det]
    exact hr σ
  · intro σ
    rw [AlgHom.map_det]
    exact hp σ

end
end AHProof
