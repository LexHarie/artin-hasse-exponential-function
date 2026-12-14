import Proof.Cofinal
import Proof.AtInfinity
import Proof.AtPrime
open OAI.PiExponent InterpolationMatrix RidoutPadic RidoutPadic.Mprime
open IrrationalityReview.OAIFormalLogAdapter
open Filter Topology
namespace AHProof
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

open MuBLog.Arith RidoutPadic.Analytic
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [NumberField E]

lemma cheap_limit {m : ℕ} (K J : ℕ) (v θ Q : ℚ) (q : Fin m → ℕ) (r η : ℝ)
    (hv : 0 < (v:ℝ)) (ht : 0 < (θ:ℝ)) (hQ : 0 < (Q:ℝ)) (hr : 0 < r)
    (hq : ∀ i, 2 ≤ q i)
    (h : (J:ℝ)*(1/r) < η * ((K:ℝ)*(θ:ℝ)^m / (((m:ℝ)+1)*v*(Q:ℝ)^m))) :
    ∀ᶠ H : ℝ in atTop, ((J * (⌊H/r⌋₊+1) *
      (realWeightedSimplex (MatrixArithmetic.logWeights q) ((Q:ℝ)*H)).card : ℕ):ℝ) ≤
      η * MatrixCounting.rowCount K v θ q H := by
  have h₁ := MatrixCounting.tendsto_row_lowIndex_ratio K v θ Q q
    (by exact_mod_cast hv) (by exact_mod_cast ht) (by exact_mod_cast hQ) hq
  have h₂ : Tendsto (fun H : ℝ => ((⌊H / r⌋₊ + 1 : ℕ) : ℝ) / H)
      atTop (𝓝 (1 / r)) := by
    simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using
      tendsto_natFloor_mul_add_one_div (div_pos zero_lt_one hr)
  filter_upwards [((h₁.const_mul η).sub (h₂.const_mul (J:ℝ))).eventually
    (lt_mem_nhds (sub_pos.mpr h)),eventually_gt_atTop 0] with H hh hH
  have ha := sub_pos.mp hh
  simp only [Nat.cast_mul]
  change _ * MatrixCounting.lowIndexCount Q q H ≤ _
  have hn : 0 < MatrixCounting.lowIndexCount Q q H := by
    by_contra! hn
    have he := le_antisymm hn (show 0 ≤ MatrixCounting.lowIndexCount Q q H by
      unfold MatrixCounting.lowIndexCount; positivity)
    simp only [he,mul_zero,div_zero] at ha
    exact (not_lt.mpr (by positivity)) ha
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ hH (mul_pos hH hn)] at ha
  apply le_of_mul_le_mul_right _ hH
  convert ha.le using 1
  ring

lemma relabel {Y : Type} [Zero Y] {K J : ℕ} (P : Y → Prop) (h0 : P 0) (u : Fin K → Y)
    (hu : ∀ i, P (u i)) (hc : (Finset.univ.image u).card ≤ J) :
    ∃ (idx : Fin K → Fin J) (mark : Fin J → Y), (∀ j, P (mark j)) ∧ mark ∘ idx = u := by
  let S := Finset.univ.image u
  let e := Fintype.equivFin ↥S
  have hl : Fintype.card ↥S ≤ J := by simpa [S] using hc
  let idx (i) := (e ⟨u i,Finset.mem_image_of_mem u (Finset.mem_univ i)⟩).castLE hl
  let mark (j : Fin J) := if h : j.val < Fintype.card ↥S then (e.symm ⟨_,h⟩).val else 0
  refine ⟨idx,mark,?_,?_⟩
  · intro j
    unfold mark
    split
    next h =>
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (e.symm ⟨j.val,h⟩).property
      rw [← hi]
      exact hu i
    · exact h0
  · funext i
    simp only [Function.comp_apply,mark,idx,Fin.coe_castLE,dif_pos (Fin.isLt _),Fin.eta,Equiv.symm_apply_apply]

structure Centres (E : Type) [Field E] [NumberField E] (Ξ : ℚ_[ℓ]) (K U J C : ℕ) (G : ℝ) where
  y : Fin K → E
  k : Fin K → ℕ
  inj : Function.Injective y
  nz : ∀ i, y i ≠ 0
  integral : ∀ i, IsIntegral ℤ (y i)
  arch : ∀ τ : E →ₐ[ℚ] ℂ, ∀ i, ‖τ (y i)‖ ≤ Real.exp G
  small : ∀ i, k i < U
  real_card : (Finset.univ.image k).card ≤ J
  local_data : ∀ τ : E →ₐ[ℚ] PadicComplex ℓ, ∃ b : Fin K → PadicComplex ℓ,
    (∀ i, ‖b i‖ ≤ 1) ∧ (Finset.univ.image b).card ≤ C ∧
    ∀ i, τ (y i) = b i * (algebraMap ℚ_[ℓ] (PadicComplex ℓ) (ArtinHasse.pExp Ξ)) ^ k i

end
end AHProof
