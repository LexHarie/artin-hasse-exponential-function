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

structure Window (ℓ K J C : ℕ) (G t : ℝ) where
  m : ℕ
  v : ℚ
  w : ℚ
  θ : ℚ
  A : ℚ
  D : ℚ
  F : ℝ
  η : ℝ
  hv : 0 < (v:ℝ)
  hw : 0 < (w:ℝ)
  ht : 0 < (θ:ℝ)
  ht1 : (θ:ℝ) < 1
  hA : 0 < (A:ℝ)
  hD : 0 < (D:ℝ)
  hD1 : (D:ℝ) ≤ 1
  hF : 0 < F
  hFt : 2 < F*(θ:ℝ)
  vol : (K:ℝ)*((w:ℝ)/v)*(θ:ℝ)^m < 1
  rlim : (J:ℝ)*(1/(w:ℝ)) < η * ((K:ℝ)*(θ:ℝ)^m / (((m:ℝ)+1)*v*(A:ℝ)^m))
  plim : (C:ℝ)*(1/(localRate ℓ/t)) < η * ((K:ℝ)*(θ:ℝ)^m / (((m:ℝ)+1)*v*(D:ℝ)^m))
  gap : G/w + Real.log 2/w + Arithmetic.lcmConstant*F*m/v + t/F + kappaL ℓ 2/v <
    t*((D:ℝ)*(1-η)-θ)-(1-(A:ℝ)*(1-η))

variable {K J C U : ℕ} {Ξ : ℚ_[ℓ]} {G t : ℝ}


theorem conflict (d : Window ℓ K J C G t)
    (c : Centres E Ξ K U J C G) (hK : 0 < K) (hJ : 0 < J) (hU : 0 < U)
    (hG : 0 ≤ G) (ht : 0 < t) (hx : ‖Ξ‖ ≤ ‖(ℓ:ℚ_[ℓ])‖^2)
    (a : Grid.Shape) (em : a.m = d.m) (ek : a.K = K)
    (ew : a.w0 = d.w) (ev : a.v0 = d.v) (et : a.theta = d.θ)
    (q : Fin d.m → ℕ) (eq : ∀ i j, i.val = j → q i = a.q j)
    (hq : ∀ i, 2 ≤ q i) (X : ℝ) (hX : 0 < X)
    (hwX : ∀ i, X ≤ MatrixArithmetic.logWeights q i)
    (herr : ∀ i, ‖(q i : ℚ_[ℓ]) - Ξ‖ ≤ Real.exp (-(t * MatrixArithmetic.logWeights q i)))
    (gap : G/d.w + Arithmetic.lcmConstant*d.F*d.m/d.v +
      Arithmetic.lcmConstant*(∑ i, 1 / MatrixArithmetic.logWeights q i) +
      realCost U d.w X 1 (MatrixArithmetic.logWeights q) (MatrixArithmetic.truncationOrders q d.F d.v)
      + t/d.F + kappaL ℓ 2/d.v < t*((d.D:ℝ)*(1-d.η)-d.θ)-(1-(d.A:ℝ)*(1-d.η))) :
    False := by
  rcases a with ⟨m,k,w0,v0,θ,σ,hw0,hv0,hθ,hσ,hs,hst,q0,w,hw,hwlog,hw1,hg⟩
  dsimp only at em ek ew ev et eq
  subst m k w0 v0 θ
  have eq' : q = fun i => q0 i.val := funext fun i => eq i _ rfl
  subst q
  let q := fun i : Fin d.m => q0 i.val
  let W := MatrixArithmetic.logWeights q
  let T := MatrixArithmetic.truncationOrders q d.F d.v
  let p (i) := (q i : ℤ)
  have hp : ∀ i, 0 < W i := fun i => MatrixArithmetic.ceil_log_weight_pos (hq i)
  have hv : 0 < d.v := by exact_mod_cast hv0
  have hθ' : 0 < d.θ := by exact_mod_cast hθ
  have c₁ := cheap_limit K J d.v d.θ d.A q d.w d.η hv0 hθ d.hA hw0 hq d.rlim
  have c₂ := cheap_limit K C d.v d.θ d.D q _ d.η hv0 hθ d.hD
    (div_pos (localRate_pos ℓ) ht) hq d.plim
  have l₁ := tendsto_log_rowCount_div K hK d.v d.θ q hv hθ' hq
  have l₂ := logLabels J hJ q hq d.w hw0
  have l₃ : Tendsto (fun H : ℝ => Real.log (⌊H/(d.w:ℝ)⌋₊+1:ℝ)/H) atTop (𝓝 0) := by
    apply tendsto_log_div_of_normalized_pow (d := 1) _ (div_pos zero_lt_one hw0)
    simpa only [pow_one, Nat.cast_add,Nat.cast_one,one_div, div_eq_mul_inv,
      mul_comm,mul_one,one_mul] using tendsto_natFloor_mul_add_one_div (div_pos zero_lt_one hw0)
  let cost := G/d.w + Arithmetic.lcmConstant*d.F*d.m/d.v +
      Arithmetic.lcmConstant*(∑ i, 1 / W i) + realCost U d.w X 1 W T + t/d.F + kappaL ℓ 2/d.v
  have hlim := (((l₁.add l₂).add l₃).add_const cost).eventually
    (gt_mem_nhds (show 0+0+0+cost < t*((d.D:ℝ)*(1-d.η)-d.θ)-(1-(d.A:ℝ)*(1-d.η)) by
      simpa only [zero_add] using gap))
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and (c₁.and (c₂.and hlim)))
  let a : Grid.Shape := ⟨d.m,K,d.w,d.v,d.θ,σ,hw0,hv0,hθ,hσ,hs,hst,q0,w,hw,hwlog,hw1,hg⟩
  obtain ⟨H,hHL,f,hf⟩ := Grid.minor a c.k c.y c.inj c.nz p hq d.F d.hFt L
  obtain ⟨hH,h1,h2,h3⟩ := hL H hHL
  have hM : (0:ℝ) < Fintype.card (Row K d.v d.θ W H) := by
    exact_mod_cast MatrixArithmetic.actual_row_card_pos hK hv0 hθ hH hp
  have hDcast : (clearingDenominator W T H : ℝ) =
      MatrixArithmetic.denominator q T H := by
    unfold clearingDenominator MatrixArithmetic.denominator
    push_cast
    rfl
  have hlogD := MatrixArithmetic.log_denominator_le (q := q) d.F d.v H d.hF.le hv0 hH hp
  rw [← hDcast] at hlogD
  obtain ⟨idx,mark,hm,he⟩ := relabel (· < U) hU c.k c.small (J:=J) (by convert c.real_card using 2; congr 1; exact Subsingleton.elim _ _)
  have hr := fun τ => atInfinity J U T p idx mark hm c.y f τ G hG (c.arch τ) q X
    hw0 hp (fun i => by simp [p]) (fun i => le_trans (by decide : 1 ≤ 2) (hq i))
    (fun i => Nat.le_ceil _) hX hwX hH d.A d.η d.hA h1
  rw [he] at hr
  have hT : ∀ i, d.F * W i ≤ (T i : ℝ) * d.v :=
    fun i => (div_le_iff₀ hv0).mp (Nat.le_ceil _)
  have hz := scaleMat_int T p c.k c.y f c.integral hw0 hp
  apply scaleMat_ne T p c.k c.y f hf
  refine det_norm_obstruction ℓ _ hz _ ((Fintype.card (Row K d.v d.θ W H):ℝ) *
    (H * (t / d.F + kappaL ℓ 2 / d.v + t * d.θ) - (t*d.D) * (1-d.η) * H)) ?_ hr ?_
  · rw [← mul_add]
    apply mul_neg_of_pos_of_neg hM
    rw [← add_div,← add_div,← lt_sub_iff_add_lt,div_lt_iff₀ hH] at h3
    change Real.log (Fintype.card (Row K d.v d.θ W H)) +
      Real.log (labelCount J W d.w H) + Real.log (⌊(H:ℝ)/(d.w:ℝ)⌋₊+1:ℝ) <
        (t*((d.D:ℝ)*(1-d.η)-d.θ)-(1-(d.A:ℝ)*(1-d.η))-cost)*H at h3
    unfold cost at h3
    linarith only [h3,hlogD]
  · intro τ
    obtain ⟨b,hb,hc,hy⟩ := c.local_data τ
    obtain ⟨i,r,hr',he'⟩ := relabel (fun x => ‖x‖ ≤ (1:ℝ)) (by simp) b hb (J:=C) (by convert hc using 2)
    rw [← he'] at hy
    exact atPrime C T p c.k i r hr' c.y f τ Ξ hx hy t d.F ht hv0 d.hF hT
      (fun i => by simpa [p] using herr i) hw0 hp hθ hH d.D d.η d.hD d.hD1 h2

end
end AHProof
