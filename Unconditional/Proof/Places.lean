import Proof.Box
open OAI.PiExponent InterpolationMatrix RidoutPadic RidoutPadic.Mprime
open IrrationalityReview.OAIFormalLogAdapter
open Filter Topology
namespace AHProof
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

open MuBLog.Arith RidoutPadic.Analytic
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [NumberField E]

open ArtinHasse IntermediateField

lemma integral_small {x : PadicComplex ℓ} (h : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  have k : IsIntegral (PadicComplexInt ℓ) x := h.tower_top
  obtain ⟨a,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp k
  change ‖(a.val : PadicComplex ℓ)‖ ≤ 1
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (x:=a.val)).mpr a.property

def evalP (z : ℚ_[ℓ]) := algebraMap ℚ_[ℓ] (PadicComplex ℓ) (pExp z)

lemma evalP_norm {z : ℚ_[ℓ]} (hz : ‖z‖ ≤ ‖(ℓ:ℚ_[ℓ])‖^2) :
    ‖evalP z‖ = 1 := by
  rw [evalP, norm_algebraMap,norm_one,mul_one]
  have h := (local_inverse hz).1
  have h1 := Padic.nonarchimedean (pExp z - 1) 1
  have h2 := Padic.nonarchimedean (1 - pExp z) (pExp z)
  rw [sub_add_cancel,norm_one] at h1
  rw [sub_add_cancel,norm_one,norm_sub_rev] at h2
  exact le_antisymm (h1.trans (max_le h.le le_rfl)) ((le_max_iff.mp h2).resolve_left h.not_ge)

lemma evalP_pow {z : ℚ_[ℓ]} (hz : ‖z‖ ≤ ‖(ℓ:ℚ_[ℓ])‖^2) (e : ℕ) :
    evalP ((e:ℚ_[ℓ])*z) = evalP z ^ e := by
  rw [evalP,evalP,(local_inverse hz).2.2,map_pow]

lemma evalP_not_one {z : ℚ_[ℓ]} (hz : ‖z‖ ≤ ‖(ℓ:ℚ_[ℓ])‖^2) (hne : z ≠ 0) :
    evalP z ≠ 1 := by
  intro h
  have h' : pExp z = 1 := (algebraMap ℚ_[ℓ] (PadicComplex ℓ)).injective
    (h.trans (map_one _).symm)
  apply hne
  rw [← (local_inverse hz).2.1,h',unitLog_one]

theorem normal_family {z : ℚ_[ℓ]} (hz : ‖z‖ ≤ ‖(ℓ:ℚ_[ℓ])‖^2)
    (ha : IsAlgebraic ℚ (pExp z)) :
    ∃ (L : IntermediateField ℚ (PadicComplex ℓ)), FiniteDimensional ℚ L ∧
      ∃ u : (L →ₐ[ℚ] PadicComplex ℓ) → Lˣ, ∀ τ : L →ₐ[ℚ] PadicComplex ℓ, τ (u τ) = evalP z := by
  let x := evalP z
  have hx : IsAlgebraic ℚ x :=
    ha.algHom ((IsScalarTower.toAlgHom ℚ ℚ_[ℓ] (PadicComplex ℓ)))
  haveI := adjoin.finiteDimensional hx.isIntegral
  let L := normalClosure ℚ ℚ⟮x⟯ (PadicComplex ℓ)
  haveI : IsNormalClosure ℚ ℚ⟮x⟯ L := Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  haveI : Normal ℚ L := IsNormalClosure.normal (K:=ℚ⟮x⟯)
  have hm : x ∈ L := le_normalClosure ℚ⟮x⟯ (mem_adjoin_simple_self ℚ x)
  refine ⟨L,inferInstance,?_⟩
  have h (τ : L →ₐ[ℚ] PadicComplex ℓ) : ∃ u : Lˣ, τ u = x := by
    have he : x ∈ τ.fieldRange := by rw [τ.fieldRange_of_normal]; exact hm
    obtain ⟨y,hy⟩ := he
    have hn : y ≠ 0 := by
      intro h
      have h0 : x = 0 := hy.symm.trans (h ▸ map_zero τ)
      have hh : ‖x‖ = 1 := evalP_norm hz
      simp [h0] at hh
    exact ⟨Units.mk0 y hn,hy⟩
  exact Classical.axiomOfChoice h

end
end AHProof
