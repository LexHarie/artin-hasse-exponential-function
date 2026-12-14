import Proof.Counting
open OAI.PiExponent InterpolationMatrix RidoutPadic RidoutPadic.Mprime
open IrrationalityReview.OAIFormalLogAdapter
open Filter Topology
namespace AHProof
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

open MuBLog.Arith RidoutPadic.Analytic
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [NumberField E]

open scoped nonZeroDivisors

theorem remove_torsion {M : Type} [AddCommGroup M] [Module.Finite ℤ M] :
    ∃ (e : ℕ) (P : Submodule ℤ M), 0 < e ∧ Module.IsTorsionFree ℤ P ∧
      ∀ x : M, e • x ∈ P := by
  let T := Submodule.torsion ℤ M
  haveI : Finite T := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
  let e := Nat.card T
  have he : 0 < e := Nat.card_pos
  let f : M →ₗ[ℤ] M := e • LinearMap.id
  let P := LinearMap.range f
  refine ⟨e,P,he,?_,fun x => ⟨x,rfl⟩⟩
  apply Submodule.isTorsionFree_iff_torsion_eq_bot.mpr
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨a,ha⟩ := Submodule.mem_torsion_iff _ |>.mp hy
  obtain ⟨x,hx⟩ := y.property
  change e • x = y.val at hx
  have ha' : (a:ℤ) • (y.val:M) = 0 := congrArg Subtype.val ha
  rw [← hx,← Nat.cast_smul_eq_nsmul ℤ,← mul_smul] at ha'
  have hxT : x ∈ T := ⟨a * (⟨(e:ℤ),mem_nonZeroDivisors_of_ne_zero
      (by exact_mod_cast he.ne')⟩ : ℤ⁰),ha'⟩
  rw [Submodule.mem_bot]
  apply Subtype.ext
  change y.val = 0
  rw [← hx]
  exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨x,hxT⟩ : T)))

theorem directions {M G : Type} [AddCommGroup M] [Finite G] (u : G → M) :
    ∃ (e r : ℕ) (φ : (Fin r → ℤ) →+ M) (v : G → Fin r → ℤ),
      0 < e ∧ Function.Injective φ ∧ ∀ g, φ (v g) = e • u g := by
  let N := Submodule.span ℤ (Set.range u)
  haveI : Module.Finite ℤ N := Module.Finite.span_of_finite ℤ (Set.finite_range u)
  obtain ⟨e,P,he,hfree,hm⟩ := remove_torsion (M:=N)
  haveI := hfree
  let b := (Module.finBasis ℤ P).equivFun
  let x (g) : N := ⟨u g,Submodule.subset_span (Set.mem_range_self g)⟩
  let y (g) : P := ⟨e • x g,hm _⟩
  let f := N.subtype.comp (P.subtype.comp b.symm.toLinearMap)
  refine ⟨e,_,f.toAddMonoidHom,fun g => b (y g),he,
    N.subtype_injective.comp (P.subtype_injective.comp b.symm.injective),?_⟩
  intro g
  change ((b.symm (b (y g))).val).val = _
  rw [b.symm_apply_apply]
  rfl

end
end AHProof
