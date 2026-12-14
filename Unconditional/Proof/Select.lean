-- Adapted from telaviv/padic-log-irrationality-exponent,
-- RidoutPadic/Mprime/Main.lean, and MuBLog/Param/Main.lean (Apache 2.0).
-- Modified to combine the two determinant estimates with one extra
-- power in the dimension parameter and to count the real labels.
import Proof.Core
import Proof.Data
import RidoutPadic.Analytic.Main

open OAI.PiExponent Filter RidoutPadic
open RidoutPadic.Mprime
open scoped Topology
namespace AHProof
noncomputable section

/-- Proved from the weighted moving-centre theorem in Proof.Geometry. -/
def MinorSupply : Prop :=
  ∀ {s Λ c R0 d : ℝ}
    (a : RationalLogReview.Parameters.SelectedParameters (0:ℝ) s Λ c R0 d)
    (R : ℚ), 0 < R → R ≠ 1 → ∀ (p : Fin a.m → ℤ) (q : Fin a.m → ℕ) (L : ℝ),
    let height := fun i : Fin a.m => a.q i.val
    let w := MatrixArithmetic.logWeights height
    ∃ H : ℚ, L ≤ (H:ℝ) ∧
    ∃ f : InterpolationMatrix.Row a.K a.v0 a.base.theta w H →
      InterpolationMatrix.Column a.w0 w H,
    (ratMinor a.K a.w0 a.v0 a.base.theta H w (MatrixArithmetic.truncationOrders height a.F0 a.v0)
      R p q f).det ≠ 0

theorem exclude_family (inter : MinorSupply)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (R : ℚ) (Ξ : ℚ_[ℓ]) (v : ℕ) (hR : 0 < R) (hR1 : R ≠ 1)
    (hLog : LogData ℓ R Ξ v) {s : ℝ} (hs : 2 < s)
    (d : MData ℓ Ξ s (Arithmetic.lcmConstant + kappaL ℓ v) (min (padicCollisionConstant ℓ v) 1)
      (Real.log (Rbar R))) : False := by
  classical
  have hK : 0 < d.sel.K := d.sel.K_pos
  have hw0 : (0 : ℝ) < (d.sel.w0 : ℝ) := d.sel.w0_pos
  have hv0 : (0 : ℝ) < (d.sel.v0 : ℝ) := d.sel.v0_pos
  have hθ : (0 : ℝ) < (d.sel.base.theta : ℝ) := d.sel.base.theta_pos
  have hθ1 : (d.sel.base.theta : ℝ) < 1 := d.sel.base.theta_lt_one
  have hA : (0 : ℝ) < (d.sel.base.A : ℝ) := d.sel.base.A_pos
  have hη := d.sel.base.eta_pos
  have hη1 := d.sel.base.eta_lt_one
  have hF := d.sel.F0_pos
  have hFθ : 2 < d.sel.F0 * (d.sel.base.theta : ℝ) := by
    have h := (div_lt_iff₀ hθ).mp d.sel.F0_large
    linarith
  have hm1 : (1 : ℝ) ≤ d.sel.m := by exact_mod_cast d.sel.m_pos
  have hFm : 1 ≤ d.sel.F0 * d.sel.m := by nlinarith
  have hκ := kappaL_nonneg ℓ v
  have hc := padicCollisionConstant_pos ℓ v hLog.depth_gt
  have hRbar := one_le_Rbar R
  let Hq : Fin d.sel.m → ℕ := fun i => d.sel.q i.val
  let p : Fin d.sel.m → ℤ := fun i => d.a i.val
  let q : Fin d.sel.m → ℕ := fun i => d.b i.val
  have hHq : ∀ i, 2 ≤ Hq i := fun i => (d.sel.approximations i.val).1
  have hw : ∀ i, 0 < MatrixArithmetic.logWeights Hq i :=
    fun i => MatrixArithmetic.ceil_log_weight_pos (hHq i)
  have hwl : ∀ i, MatrixArithmetic.logWeights Hq i = d.sel.w (i.val + 1) :=
    fun i => (d.sel.w_log i.val).symm
  have hws : ∀ i, d.sel.wstar ≤ MatrixArithmetic.logWeights Hq i := fun i => by
    rw [hwl]; exact d.sel.wstar_lower i
  -- the fixed error terms
  set E1 := Arithmetic.lcmConstant * d.sel.F0 * d.sel.m / (d.sel.v0 : ℝ) +
    Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights Hq i +
    realCost d.sel.K (d.sel.w0 : ℝ) d.sel.wstar (Rbar R) (MatrixArithmetic.logWeights Hq)
      (MatrixArithmetic.truncationOrders Hq d.sel.F0 (d.sel.v0 : ℝ)) with hE1
  set E2 := s / d.sel.F0 + kappaL ℓ v / (d.sel.v0 : ℝ) with hE2
  set slack := slackOf d.sel.toFixedParameters with hslack
  have hextra : ∑ i, Real.log ((d.sel.K : ℝ) +
      (MatrixArithmetic.truncationOrders Hq d.sel.F0 (d.sel.v0 : ℝ) i : ℝ)) /
        MatrixArithmetic.logWeights Hq i < slack / 2 := by
    have hne : (Finset.univ : Finset (Fin d.sel.m)).Nonempty :=
      ⟨⟨0, by have := d.sel.m_pos; omega⟩, Finset.mem_univ _⟩
    calc _ < ∑ _i : Fin d.sel.m, slack / 2 / d.sel.m :=
          Finset.sum_lt_sum_of_nonempty hne (fun i _ => d.extra i.val)
      _ = slack / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hE : E1 + E2 < d.sel.epsilon + slack := by
    have h1 := d.sel.initial_margin
    have h2 := d.sel.dimension_margin
    have h3 := d.sel.weight_margin
    have hlog2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hKr : (1 : ℝ) ≤ d.sel.K := by exact_mod_cast d.sel.K_pos
    have hlogR := Real.log_nonneg hRbar
    -- the `v₀`-terms
    have hv : Arithmetic.lcmConstant * d.sel.F0 * d.sel.m / (d.sel.v0 : ℝ) +
        kappaL ℓ v / (d.sel.v0 : ℝ) ≤
        ((Arithmetic.lcmConstant + kappaL ℓ v) * d.sel.F0 * d.sel.m + 2 * Real.log 2) /
          (d.sel.v0 : ℝ) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hv0.le
      nlinarith
    -- the `w₀`-terms
    have hw0t : (((d.sel.K : ℝ) - 1) * Real.log (Rbar R) + Real.log 2) / (d.sel.w0 : ℝ) ≤
        (1 * (d.sel.K : ℝ) + ((d.sel.K : ℝ) - 1) * Real.log (Rbar R)) / (d.sel.w0 : ℝ) := by
      apply div_le_div_of_nonneg_right _ hw0.le
      linarith
    -- the weight terms
    have hsum_eq : ∑ i, 1 / MatrixArithmetic.logWeights Hq i =
        ∑ i : Fin d.sel.m, 1 / d.sel.w (i.val + 1) :=
      Finset.sum_congr rfl fun i _ => by rw [hwl]
    have hsum0 : 0 ≤ ∑ i : Fin d.sel.m, 1 / d.sel.w (i.val + 1) :=
      Finset.sum_nonneg fun i _ => div_nonneg zero_le_one
        (le_trans zero_le_one (d.sel.w_one_le _))
    have hwt : Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights Hq i ≤
        (Arithmetic.lcmConstant + kappaL ℓ v) * ∑ i : Fin d.sel.m, 1 / d.sel.w (i.val + 1) := by
      rw [hsum_eq]
      nlinarith
    have hwec : (Real.log 2 + Real.log 2) / d.sel.wstar ≤
        RationalLogReview.Parameters.weightErrorCoefficient s d.sel.base.theta 1 d.sel.K /
          d.sel.wstar := by
      apply div_le_div_of_nonneg_right _ d.sel.wstar_pos.le
      unfold RationalLogReview.Parameters.weightErrorCoefficient
      have h4 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
      have h5 : 0 ≤ Real.log (2 * (d.sel.K : ℝ)) := Real.log_nonneg (by linarith)
      have h6 : 0 ≤ Real.log (2 * 1 * (d.sel.K : ℝ)) := Real.log_nonneg (by linarith)
      linarith
    rw [add_div] at hwec
    rw [hE1, hE2]
    unfold realCost entryCost excess
    linarith
  have hgapE : E1 + E2 < s * ((d.sel.base.A : ℝ) * (1 - d.sel.base.eta) - d.sel.base.theta) -
      (1 - d.sel.base.theta) := by
    have : slack ≤ s * ((d.sel.base.A : ℝ) * (1 - d.sel.base.eta) - d.sel.base.theta) -
        (1 - d.sel.base.theta) - d.sel.epsilon := min_le_left _ _
    linarith
  have hE1lt : 1 + E1 + E2 < 2 := by
    have : slack ≤ 1 / 2 := min_le_right _ _
    have := d.sel.epsilon_le_half
    linarith
  -- asymptotics in `H`
  let c := min (padicCollisionConstant ℓ v) 1
  have hcpos : 0 < c := lt_min hc one_pos
  have hcolT := MatrixCounting.tendsto_collisionRatio d.sel.K d.sel.v0 d.sel.base.theta d.sel.base.A
    Hq (by exact_mod_cast hv0) (by exact_mod_cast hθ) (by exact_mod_cast hA) hHq
    c d.sel.base.eta
  have hcollim : 2 < c * d.sel.base.eta ^ 2 * (d.sel.K : ℝ) *
      (d.sel.base.theta : ℝ) ^ d.sel.m /
      (((d.sel.m : ℝ) + 1) * (d.sel.v0 : ℝ) * (d.sel.base.A : ℝ) ^ d.sel.m) := by
    have h := d.sel.collision_margin
    calc (2 : ℝ) < _ := h
      _ = _ := by ring
  have hρT : Tendsto (fun H : ℝ => Real.log (MatrixCounting.rowCount d.sel.K d.sel.v0
      d.sel.base.theta Hq H) / H +
      Real.log (labelCount d.sel.K (MatrixArithmetic.logWeights Hq) d.sel.w0 H) / H +
      padicCollisionConstant ℓ v / H) atTop (𝓝 0) := by
    have h1 := tendsto_log_rowCount_div d.sel.K hK d.sel.v0 d.sel.base.theta Hq
      (by exact_mod_cast hv0) (by exact_mod_cast hθ) hHq
    have h2 : Tendsto (fun H : ℝ => padicCollisionConstant ℓ v / H) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (h1.add (logLabels d.sel.K hK Hq hHq d.sel.w0 hw0)).add h2
  have ev1 : ∀ᶠ H : ℝ in atTop, E1 + E2 + Real.log (MatrixCounting.rowCount d.sel.K d.sel.v0
      d.sel.base.theta Hq H) / H +
      Real.log (labelCount d.sel.K (MatrixArithmetic.logWeights Hq) d.sel.w0 H) / H +
      padicCollisionConstant ℓ v / H <
      s * ((d.sel.base.A : ℝ) * (1 - d.sel.base.eta) - d.sel.base.theta) -
        (1 - d.sel.base.theta) := by
    have h := (tendsto_const_nhds (x := E1 + E2)).add hρT
    rw [add_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds hgapE)] with H hH
    linarith
  have ev2 : ∀ᶠ H : ℝ in atTop, 1 + E1 + E2 + Real.log (MatrixCounting.rowCount d.sel.K d.sel.v0
      d.sel.base.theta Hq H) / H +
      Real.log (labelCount d.sel.K (MatrixArithmetic.logWeights Hq) d.sel.w0 H) / H +
      padicCollisionConstant ℓ v / H <
      c * d.sel.base.eta ^ 2 *
        MatrixCounting.rowCount d.sel.K d.sel.v0 d.sel.base.theta Hq H /
        (H * MatrixCounting.lowIndexCount d.sel.base.A Hq H) := by
    have h := hcolT.sub ((tendsto_const_nhds (x := 1 + E1 + E2)).add hρT)
    rw [add_zero] at h
    have h' := h.eventually (lt_mem_nhds (sub_pos.mpr (by linarith : 1 + E1 + E2 < _)))
    filter_upwards [h'] with H hH
    linarith
  have ev3 := hcolT.eventually (lt_mem_nhds (lt_trans (by norm_num : (1:ℝ)<2) hcollim))
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((ev1.and ev2).and ev3)
  obtain ⟨H, hLH, selection, hdet⟩ := inter d.sel R hR hR1 p q (max L d.sel.w0)
  have hHw : (d.sel.w0:ℝ) ≤ (H:ℝ) := (le_max_right _ _).trans hLH
  have hHr : (0 : ℝ) < (H : ℝ) := hw0.trans_le hHw
  obtain ⟨⟨hev1, hev2⟩, hev3⟩ := hL H ((le_max_left _ _).trans hLH)
  have hKbound : (2 : ℝ) * d.sel.K ≤ d.sel.w0 := by
    have h2 := d.sel.dimension_margin
    have he := d.sel.epsilon_le_half
    have hD := Real.log_nonneg hRbar
    have hK1 : (1 : ℝ) ≤ d.sel.K := by exact_mod_cast d.sel.K_pos
    have hΛ := add_pos_of_pos_of_nonneg Arithmetic.lcmConstant_pos hκ
    have hfirst : 0 ≤ ((Arithmetic.lcmConstant + kappaL ℓ v) * d.sel.F0 * (d.sel.m:ℝ)
        + 2 * Real.log 2) / (d.sel.v0 : ℝ) := by
      have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
      positivity
    have hsecond : (1 * (d.sel.K:ℝ) + ((d.sel.K:ℝ) - 1) * Real.log (Rbar R)) /
        (d.sel.w0:ℝ) < 1/6 := by linarith
    rw [div_lt_iff₀ hw0] at hsecond
    linarith [mul_nonneg (sub_nonneg.mpr hK1) hD]
  have hcount := MuBLog.Param.CheapTags.cheap_count_of_collision (K:=d.sel.K)
    (M:=Fintype.card (InterpolationMatrix.Row d.sel.K d.sel.v0 d.sel.base.theta
      (MatrixArithmetic.logWeights Hq) H))
    (N:=(realWeightedSimplex (MatrixArithmetic.logWeights Hq) ((d.sel.base.A:ℝ)*H)).card)
    hw0 hHw hKbound (min_le_right (padicCollisionConstant ℓ v) 1) hη.le hη1.le hev3.le
  have hcol' := hev2.trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show c ≤ padicCollisionConstant ℓ v from min_le_left _ _) (sq_nonneg _))
        (show 0 ≤ MatrixCounting.rowCount d.sel.K d.sel.v0 d.sel.base.theta Hq H from
          Nat.cast_nonneg _))
    (mul_nonneg hHr.le (show 0 ≤ MatrixCounting.lowIndexCount d.sel.base.A Hq H from
      Nat.cast_nonneg _)))
  -- the remaining hypotheses of `contradiction_at`
  have hp : ∀ i, |(p i : ℝ)| ≤ Hq i := by
    intro i
    have h := d.height i.val
    have : |p i| ≤ (Hq i : ℤ) := by rw [h]; exact le_max_left _ _
    exact_mod_cast this
  exact contradiction_integer RidoutPadic.Analytic.padicAnalytic ℓ R Ξ v hLog hK (d.sel.w0 : ℝ) (d.sel.v0 : ℝ)
    (d.sel.base.theta : ℝ) d.sel.F0 (d.sel.base.A : ℝ) d.sel.base.eta s (H : ℝ) d.sel.wstar (Rbar R)
    Hq p q hw0 hv0 hθ hF hHr hA hη hη1 (by linarith) hHq hp (funext fun i => d.one i.val) (fun i => d.b_pos i.val)
    (fun i => d.b_ndvd i.val) (fun i => d.approx i.val) d.sel.wstar_pos hws
    (le_max_left _ _) (le_max_right _ _) selection hdet hcount hev1 hcol'


theorem integer_estimate (inter : MinorSupply) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (R : ℚ) (Ξ : ℚ_[ℓ]) (v : ℕ) (hR : 0 < R) (hR1 : R ≠ 1) (hLog : LogData ℓ R Ξ v) :
    ∃ N : ℕ, ∀ A : ℕ, N < A → 1 ≤ ‖Ξ - A‖ * (A:ℝ)^2 := by
  by_contra! h
  let s : ℝ := 5/2
  have hs : 2 < s := by norm_num [s]
  have hbad : ∀ X : ℝ, ∃ a : ℤ, ∃ b H : ℕ, 0 < b ∧ ¬ ℓ ∣ b ∧ b = 1 ∧
      (H : ℤ) = max |a| (b : ℤ) ∧ 2 ≤ H ∧ X < Real.log H ∧
      ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ ≤ Real.exp (-((s-1) * (⌈Real.log H⌉₊ : ℝ))) := by
    intro X
    obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (max X 4))
    obtain ⟨A,hA,he⟩ := h (N+1)
    have ha : 2 ≤ A := by omega
    have ha1 : (1:ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
    have hp : (0:ℝ) < A := by linarith
    have hx : max X 4 < Real.log A :=
      (Real.lt_log_iff_exp_lt hp).mpr (hN.trans (by exact_mod_cast (show N < A by omega)))
    refine ⟨A,1,A,one_pos,hℓ.out.not_dvd_one,rfl,?_,ha,(le_max_left _ _).trans_lt hx,?_⟩
    · rw [Nat.abs_cast,max_eq_left (by omega)]
    rw [Int.cast_natCast, Nat.cast_one,one_mul,norm_sub_rev]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (A:ℝ)^2 by positivity)
    apply he.le.trans
    rw [← Real.exp_log (by positivity : (0:ℝ) < (A:ℝ)^2),← Real.exp_add,
      Real.one_le_exp_iff, Real.log_pow]
    have hw := Nat.ceil_lt_add_one (Real.log_nonneg ha1)
    have := (le_max_right X 4).trans_lt hx
    unfold s
    push_cast
    linarith
  have hΛ := add_pos_of_pos_of_nonneg Arithmetic.lcmConstant_pos (kappaL_nonneg ℓ v)
  obtain ⟨d⟩ := exists_mData ℓ Ξ s (Arithmetic.lcmConstant + kappaL ℓ v)
    (min (padicCollisionConstant ℓ v) 1) (Real.log (Rbar R)) hs hΛ
    (lt_min (padicCollisionConstant_pos ℓ v hLog.depth_gt) one_pos)
    (Real.log_nonneg (one_le_Rbar R)) hbad
  exact exclude_family inter ℓ R Ξ v hR hR1 hLog hs d

end
end AHProof
