module
public import ArtinHasse.Roots
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.NumberTheory.Padics.Complex

@[expose] public section
noncomputable section
namespace ArtinHasse
open PadicComplex NormedSpace IntermediateField
variable {p : ℕ} [hp : Fact p.Prime]

/-- Statement of the trdeg bound over Cp, in the finite-tuple form used in
the source manuscript. This is an assumption in the application below. -/
def CpSchanuel (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ_[p]), (∀ i, ‖z i‖ < (p:ℝ)^(-1 / ((p:ℝ) - 1))) →
    (Module.finrank ℚ (Submodule.span ℚ (Set.range z)) : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z)))

def embedP (p : ℕ) [Fact p.Prime] : ℚ_[p] →ₐ[ℚ] ℂ_[p] :=
  (algebraMap ℚ_[p] ℂ_[p]).toRatAlgHom

lemma embed_norm (x : ℚ_[p]) : ‖embedP p x‖ = ‖x‖ :=
  norm_algebraMap' ℂ_[p] x

lemma embed_exp (x : ℚ_[p]) : exp (embedP p x) = embedP p (pExp x) := by
  have hi : Isometry (embedP p) := AddMonoidHomClass.isometry_of_norm _ embed_norm
  rw [NormedSpace.exp_eq_tsum_div, pExp, hi.isClosedEmbedding.map_tsum]
  simp only [map_div₀, map_pow, map_natCast]

lemma in_exp_disc (p : ℕ) [hp : Fact p.Prime] :
    ‖(p : ℚ_[p])‖^2 < (p:ℝ)^(-1 / ((p:ℝ) - 1)) := by
  have ht : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  rw [Padic.norm_p, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by linarith : (0:ℝ) ≤ p)]
  apply Real.rpow_lt_rpow_of_exponent_lt (by linarith)
  rw [lt_div_iff₀ (by linarith : 0 < (p:ℝ) - 1)]
  push_cast
  linarith

/-- Restrict the theorem in Cp to the smaller closed ball in Qp.
Both the exponential and the generated intermediate field are transported. -/
theorem restrict_schanuel (sch : CpSchanuel p) (d : ℕ) : smallSchanuel p d := by
  intro z hz hi
  let e : Fin (d+d) ≃ Fin d ⊕ Fin d := finSumFinEquiv.symm
  let f := embedP p
  have hi' : LinearIndependent ℚ (f ∘ z) :=
    hi.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr f.injective)
  have hh := sch (d+d) ((f ∘ z) ∘ e) (fun i =>
    (embed_norm (z (e i))).trans_lt ((hz _).trans_lt (in_exp_disc p)))
  rw [finrank_span_eq_card (hi'.comp e e.injective), Fintype.card_fin] at hh
  rw [two_mul]
  have he : exp ∘ ((f ∘ z) ∘ e) = (f ∘ (pExp ∘ z)) ∘ e := by
    funext i
    exact embed_exp _
  let U := Set.range z ∪ Set.range (pExp ∘ z)
  have hF : IntermediateField.adjoin ℚ
      (Set.range ((f ∘ z) ∘ e) ∪ Set.range (exp ∘ ((f ∘ z) ∘ e))) =
      (IntermediateField.adjoin ℚ U).map f := by
    unfold U
    rw [he, e.surjective.range_comp, e.surjective.range_comp, Set.range_comp f,
      Set.range_comp f, ← Set.image_union, ← IntermediateField.adjoin_map]
  refine hh.trans (le_trans (le_of_eq (congrArg
    (fun L : IntermediateField ℚ ℂ_[p] => Algebra.trdeg ℚ L) hF)) ?_)
  exact (AlgEquiv.trdeg_eq (IntermediateField.equivMap (IntermediateField.adjoin ℚ U) f)).symm.le

theorem twisted_values_from_Cp {ζ : ℚ_[p]} (hz : ζ^(p-1) = 1) (sch : CpSchanuel p) :
    let d := (minpoly ℚ ζ).natDegree
    let A := fun i : Fin d => E (ζ^i.val * (p:ℚ_[p]))
    let B := fun i : Fin d => E (ζ^i.val * (p:ℚ_[p])^p)
    ∃ S : Set ℚ_[p], S ⊆ Set.range A ∪ Set.range B ∧
      AlgebraicIndependent ℚ ((↑) : S → ℚ_[p]) ∧ 2*d ≤ S.ncard + 1 :=
  twisted_values hz (restrict_schanuel sch _)

end ArtinHasse
