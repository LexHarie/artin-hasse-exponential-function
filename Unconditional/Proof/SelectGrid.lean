import Proof.Conflict
open OAI.PiExponent InterpolationMatrix RidoutPadic RidoutPadic.Mprime
open IrrationalityReview.OAIFormalLogAdapter
open Filter Topology
namespace AHProof
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

open MuBLog.Arith RidoutPadic.Analytic
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [NumberField E]

def TooGood (Ξ : ℚ_[ℓ]) (t : ℝ) : Prop :=
  ∀ X : ℝ, ∃ A : ℕ, 2 ≤ A ∧ X < Real.log A ∧
    ‖(A : ℚ_[ℓ]) - Ξ‖ ≤ Real.exp (-(t * (⌈Real.log A⌉₊ : ℝ)))

variable {K J C U : ℕ} {Ξ : ℚ_[ℓ]} {G t : ℝ}

theorem exclude (d : Window ℓ K J C G t)
    (c : Centres E Ξ K U J C G) (hK : 0 < K) (hJ : 0 < J) (hU : 0 < U)
    (hG : 0 ≤ G) (ht : 0 < t) (hx : ‖Ξ‖ ≤ ‖(ℓ:ℚ_[ℓ])‖^2)
    (hbad : TooGood Ξ t) : False := by
  obtain ⟨σ,hσ,hs,_,hst⟩ := exists_small_rational_sigma d.m _ 0 d.θ d.vol zero_lt_one d.ht1
  let slack := t*((d.D:ℝ)*(1-d.η)-d.θ)-(1-(d.A:ℝ)*(1-d.η)) -
    (G/d.w + Real.log 2/d.w + Arithmetic.lcmConstant*d.F*d.m/d.v + t/d.F + kappaL ℓ 2/d.v)
  have hδ : 0 < slack := sub_pos.mpr d.gap
  let ε := slack / (4*(d.m+1:ℝ))
  have he : 0 < ε := by unfold ε; positivity
  have he' : (d.m:ℝ)*ε < slack/4 := by
    unfold ε
    field_simp
    linarith
  obtain ⟨X,hX,hlog⟩ := exists_log_margin U hU d.F d.v ε d.hF.le d.hv he
  let R := Arithmetic.lcmConstant*d.m + 2*Real.log 2
  let Y := max X (R/(slack/2))
  have hY : 0 < Y := lt_of_lt_of_le (by linarith : 0 < X) (le_max_left _ _)
  have hy : R/Y ≤ slack/2 := by
    rw [div_le_iff₀ hY,mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < slack/2)).mp (le_max_right _ _)
  let Good := fun a : ℤ × ℕ =>
    ‖(a.2 : ℚ_[ℓ]) - Ξ‖ ≤ Real.exp (-(t * (⌈Real.log a.2⌉₊ : ℝ)))
  have hgood : ∀ L : ℝ, ∃ a : ℤ × ℕ, Good a ∧ 2 ≤ a.2 ∧ L < Real.log a.2 := by
    intro L
    obtain ⟨A,hA,hL,ha⟩ := hbad L
    exact ⟨(0,A),ha,hA,hL⟩
  obtain ⟨_,q,w,hw,hwlog,happ,hw1,hg⟩ :=
    MuBLog.Param.exists_normalized_good Good hgood Y
      (OAI.PiExponentApprox.weightSeparationFactor d.m
        (interpolationSeparationConstant d.m σ) d.w d.v d.θ)
  let a : Grid.Shape := ⟨d.m,K,d.w,d.v,d.θ,σ,d.hw,d.hv,d.ht,hσ,hs,hst,q,w,hw,hwlog,hw1,
    fun i hi _ => hg i hi⟩
  let Q := fun i : Fin d.m => q i.val
  let W := MatrixArithmetic.logWeights Q
  let T := MatrixArithmetic.truncationOrders Q d.F d.v
  have hwY : ∀ i, Y ≤ W i := by
    intro i
    have hl := (happ i.val).2.2
    rw [hwlog] at hl
    exact hl.le
  refine conflict d c hK hJ hU hG ht hx a rfl rfl rfl rfl rfl Q
    (fun i j e => by subst j; rfl) (fun i => (happ i.val).2.1) Y hY hwY
    (fun i => (happ i.val).1) ?_
  have hsum : (∑ i, 1 / W i) ≤ (d.m:ℝ) * (1/Y) := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => 1/W i) (1/Y)
      (fun i _ => one_div_le_one_div_of_le hY (hwY i))
  have hl : (∑ i, Real.log ((U:ℝ)+T i)/W i) ≤ (d.m:ℝ)*ε := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => Real.log ((U:ℝ)+T i)/W i) ε
      (fun i _ => (hlog (W i) ((le_max_left _ _).trans (hwY i))).le)
  have hl' := mul_le_mul_of_nonneg_left hsum Arithmetic.lcmConstant_pos.le
  unfold realCost entryCost excess
  rw [Real.log_one,mul_zero,zero_add]
  unfold R at hy
  rw [add_div,mul_div_assoc] at hy
  change _ + _ + _ + (Real.log 2 / Y + Real.log 2 / (d.w:ℝ) +
      (∑ i, Real.log ((U:ℝ)+T i)/W i) +
      (Real.log 2 / Y + ∑ i, Real.log ((U:ℝ)+T i)/W i)) + _ + _ < _
  unfold slack at hy he'
  simp only [div_eq_mul_inv] at hy he' hl' hl ⊢
  linarith only [hy,he',hl',hl]

end
end AHProof
