import Proof.Packing
open Filter Topology Real
namespace AHProof
noncomputable section

lemma root_limit (x : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ) * (exp (x / n) - 1)) atTop (𝓝 x) := by
  have ht : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat, by
        filter_upwards [eventually_gt_atTop 0] with n hn
        exact Set.mem_Ioi.mpr (by positivity)⟩
  have hf : HasDerivAt (fun y : ℝ => exp (x*y)) x 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul x).exp
  simpa [Function.comp_def,smul_eq_mul,div_eq_mul_inv] using
    hf.tendsto_slope_zero_right.comp ht

/-- Simultaneously balance the number of ordinary labels, the number of
p-adic labels, and the volume required by the interpolation theorem.
P is d * W. The cutoffs can all be taken rational. -/
theorem choose_cutoffs (P δ ν : ℝ) (hP : (2:ℝ)^δ < P) (hν : 0 < ν)
    (hgap : 1 < ν*δ) :
    ∃ l : ℕ, 0 < l ∧ ∃ θ D A : ℚ, 0 < (θ:ℝ) ∧ (θ:ℝ) < D ∧ (D:ℝ) < 1 ∧
      0 < (A:ℝ) ∧ P * (θ:ℝ)^l > 1 ∧ 2*(A:ℝ)^l < 1 ∧
      P*(D:ℝ)^l < (2:ℝ)^δ ∧ 1-(A:ℝ) < ν*((D:ℝ)-θ) := by
  let a := log 2
  let b := log P
  have ha : 0 < a := log_pos (by norm_num)
  have hp : 0 < P := (show 0 < (2:ℝ)^δ by positivity).trans hP
  have hab : a*δ < b := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] at hP
    exact (lt_log_iff_exp_lt hp).mpr hP
  have hlim := (((root_limit (a*δ-b)).sub (root_limit (-b))).const_mul ν).add (root_limit (-a))
  have hpos : 0 < ν * ((a*δ-b) - -b) + -a := by
    nlinarith [mul_lt_mul_of_pos_right hgap ha]
  obtain ⟨l,hl,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hlim.eventually (lt_mem_nhds hpos))).exists
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  let t := exp (-b/l)
  let u := exp ((a*δ-b)/l)
  let v := exp (-a/l)
  have hgap' : 1-v < ν*(u-t) := by
    change 0 < ν * ((l:ℝ)*(u-1) - (l:ℝ)*(t-1)) + (l:ℝ)*(v-1) at h
    apply lt_of_mul_lt_mul_left _ hl'.le
    linarith
  have hu : u < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (sub_neg.mpr hab) hl')
  have hv : v < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos ha) hl')
  obtain ⟨A,hA,hAv⟩ := exists_rat_btwn
    (show max 0 (1-ν*(u-t)) < v from max_lt (exp_pos _) (by linarith))
  have hA0 := (le_max_left _ _).trans_lt hA
  have hA1 := hAv.trans hv
  have hAt := (le_max_right _ _).trans_lt hA
  have htu : t < u-(1-A)/ν := by
    rw [lt_sub_comm,div_lt_iff₀ hν]; linarith
  obtain ⟨θ,htθ,hθu⟩ := exists_rat_btwn htu
  obtain ⟨D,hθD,hDu⟩ := exists_rat_btwn
    (show (θ:ℝ)+(1-A)/ν < u by linarith)
  have hθ := (show 0 < t from exp_pos _).trans htθ
  have hD := (lt_add_of_pos_right (θ:ℝ) (div_pos (sub_pos.mpr hA1) hν)).trans hθD
  have he (x : ℝ) : exp (x / l) ^ l = exp x := by
    rw [← exp_nat_mul, mul_div_cancel₀ _ hl'.ne']
  refine ⟨l,hl,θ,D,A,hθ,hD,hDu.trans hu,hA0,?_,?_,?_,?_⟩
  · have hr := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ htθ (exp_pos _).le hl.ne') hp
    unfold t at hr
    rwa [he,exp_neg,show exp b = P from exp_log hp,mul_inv_cancel₀ hp.ne'] at hr
  · have hr := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hAv hA0.le hl.ne')
      (by norm_num : (0:ℝ)<2)
    unfold v at hr
    rw [he,exp_neg,show exp a = 2 from exp_log (by norm_num)] at hr
    norm_num at hr
    exact hr
  · have hr := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hDu (hθ.trans hD).le hl.ne') hp
    unfold u at hr
    rw [he,exp_sub,show exp b = P from exp_log hp,mul_div_cancel₀ _ hp.ne'] at hr
    rwa [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  · have hx : (1-(A:ℝ))/ν < D-θ := by linarith
    rw [div_lt_iff₀ hν] at hx
    linarith
end
end AHProof
