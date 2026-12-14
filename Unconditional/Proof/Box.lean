import Proof.OneHeight
open OAI.PiExponent InterpolationMatrix RidoutPadic RidoutPadic.Mprime
open IrrationalityReview.OAIFormalLogAdapter
open Filter Topology
namespace AHProof
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

open MuBLog.Arith RidoutPadic.Analytic
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [NumberField E]

variable {r : ℕ} (φ : (Fin r → ℤ) →+ Additive Eˣ)
theorem heightBox :
    ∃ g : ℝ, 0 ≤ g ∧ ∀ M : ℕ, ∃ c : E, c ≠ 0 ∧
      ∀ a : Fin r → ℤ, (∀ j, (a j).natAbs < M) → BoundedInt (c*valL φ a) (g*M) := by
  let e (i : Fin r) : Fin r → ℤ := Pi.single i 1
  choose d A hd ha hb using fun i => oneHeight φ (e i)
  refine ⟨∑ i, A i,Finset.sum_nonneg (fun i _ => ha i),fun M =>
    ⟨∏ i, (d i)^M, Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hd i),?_⟩⟩
  intro a h
  have hsum : ∑ i, a i • e i = a := by
    ext j
    simp [e,Finset.sum_apply,← Pi.single_smul,Finset.sum_pi_single]
  have H (s : Finset (Fin r)) :
      BoundedInt ((∏ i ∈ s, (d i)^M)*valL φ (∑ i ∈ s, a i • e i)) ((∑ i ∈ s, A i)*M) := by
    induction s using Finset.induction_on with
    | empty =>
      simp [valL_zero,BoundedInt,isIntegral_one]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.sum_insert hi,valL_add,add_mul,
        mul_mul_mul_comm]
      exact (hb i M _ (h i)).mul ih
  simpa only [hsum] using H Finset.univ

end
end AHProof
