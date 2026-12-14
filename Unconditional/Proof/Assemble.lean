import Proof.Places
import Proof.Code
open OAI.PiExponent InterpolationMatrix RidoutPadic RidoutPadic.Mprime
open IrrationalityReview.OAIFormalLogAdapter
open Filter Topology
namespace AHProof
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

open MuBLog.Arith RidoutPadic.Analytic
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [NumberField E]

variable {r : ℕ} {Ξ : ℚ_[ℓ]} {φ : (Fin r → ℤ) →+ Additive Eˣ}
  {v : (E →ₐ[ℚ] PadicComplex ℓ) → Fin r → ℤ}

lemma card_transport {T Y Z : Type} [DecidableEq Y] [DecidableEq Z]
    (S : Finset T) (j : Fin S.card → T) (hj : ∀ i, j i ∈ S)
    (f : T → Y) (b : Y → Z) :
    (Finset.univ.image (fun i => b (f (j i)))).card ≤ (S.image f).card := by
  refine le_trans (Finset.card_le_card (t:= (S.image f).image b) ?_) Finset.card_image_le
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image_of_mem b (Finset.mem_image_of_mem f (hj i))

lemma assemble (hΞ : ‖Ξ‖ ≤ ‖(ℓ:ℚ_[ℓ])‖^2) (hφ : Function.Injective φ)
    (hv : ∀ τ : E →ₐ[ℚ] PadicComplex ℓ, τ (valL φ (v τ)) = evalP Ξ)
    {T : Type} (S : Finset T) (a : T → Fin r → ℤ) (f : T → ℕ) (ha : Function.Injective a)
    (U J C : ℕ) (G : ℝ) (c : E) (hc : c ≠ 0)
    (hint : ∀ x, BoundedInt (c * valL φ (a x)) G)
    (hf : ∀ x, f x < U) (hj : (S.image f).card ≤ J)
    (hp : ∀ τ, (S.image (fun x j => a x j - (f x:ℤ) * v τ j)).card ≤ C) :
    Nonempty (Centres E Ξ S.card U J C G) := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let j (i) := (e i).val
  have hjs (i) : j i ∈ S := (e i).property
  have hji : Function.Injective j := Subtype.val_injective.comp e.injective
  let y (i) := c * valL φ (a (j i))
  refine ⟨⟨y,fun i => f (j i),?_,fun i => mul_ne_zero hc (valL_nz φ _),
    fun i => (hint (j i)).1,fun τ i => (hint (j i)).2 τ,fun i => hf _,?_,?_⟩⟩
  · exact fun _ _ h => hji (ha (valL_inj φ hφ (mul_left_cancel₀ hc h)))
  · exact (card_transport S j hjs f id).trans hj
  intro τ
  let q (x) := a x - f x • v τ
  let b (z) := τ (c * valL φ z)
  have he (i) : τ (y i) = b (q (j i)) * evalP Ξ ^ f (j i) := by
    unfold b
    rw [← hv τ,← map_pow,← valL_mul,← map_mul,
      mul_assoc,← valL_add]
    simp only [q,sub_add_cancel,y]
  refine ⟨fun i => b (q (j i)),?_,?_,he⟩
  · intro i
    have h := integral_small (IsIntegral.map τ (hint (j i)).1)
    change ‖τ (y i)‖ ≤ 1 at h
    rwa [he,norm_mul,norm_pow,evalP_norm hΞ,one_pow,mul_one] at h
  · refine (card_transport S j hjs q b).trans ?_
    have hq : q = (fun x j => a x j - (f x:ℤ) * v τ j) := by
      funext x i
      simp [q,nsmul_eq_mul]
    rw [hq]
    exact hp τ

end
end AHProof
