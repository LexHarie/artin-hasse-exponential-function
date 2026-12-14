-- Adapted from telaviv/padic-log-irrationality-exponent,
-- RidoutPadic/Mprime/Main.lean (Apache 2.0) and sources credited there.
-- Modified to use the parameter exponent s for integer errors at s-1.
import RidoutPadic.Mprime.Core
import MuBLog.Param.Data
import RationalLogAsymptotic

open OAI.PiExponent Filter RidoutPadic
open RidoutPadic.Mprime
open scoped Topology
namespace AHProof
noncomputable section

/-- `R̄ = max(|R₁|, R₂)`. -/
def Rbar (R : ℚ) : ℝ := max |(R.num : ℝ)| (R.den : ℝ)

theorem one_le_Rbar (R : ℚ) : 1 ≤ Rbar R :=
  le_trans (by exact_mod_cast R.den_pos) (le_max_right _ _)

theorem kappaL_nonneg (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (v : ℕ) : 0 ≤ kappaL ℓ v := by
  have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt
  unfold kappaL
  have : 0 ≤ 2 / ((ℓ : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
  have := Real.log_nonneg hℓ1.le
  positivity

theorem padicCollisionConstant_pos (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (v : ℕ)
    (hd : 1 < ((ℓ : ℝ) - 1) * v) : 0 < padicCollisionConstant ℓ v := by
  have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt
  have hpos : 0 < (v : ℝ) - 1 / ((ℓ : ℝ) - 1) := by
    rw [sub_pos, div_lt_iff₀ (by linarith)]
    linarith
  unfold padicCollisionConstant
  have := Real.log_pos hℓ1
  positivity

/-! ## The weight threshold for the `X`-factor cost of Lemma 4.4 -/

theorem exists_log_margin (K : ℕ) (hK : 1 ≤ K) (F v0 δ : ℝ) (hF : 0 ≤ F) (hv0 : 0 < v0)
    (hδ : 0 < δ) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ w : ℝ, X ≤ w → Real.log ((K : ℝ) + ⌈F * w / v0⌉₊) / w < δ := by
  set c₁ : ℝ := K + 1 + F / v0 with hc₁
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hFv : 0 ≤ F / v0 := div_nonneg hF hv0.le
  have hc₁1 : 1 ≤ c₁ := by linarith
  have hlim : Tendsto (fun w : ℝ => Real.log c₁ / w + Real.log w / w) atTop (𝓝 0) := by
    have h1 : Tendsto (fun w : ℝ => Real.log c₁ / w) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun w : ℝ => Real.log w / w) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using h1.add h2
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((hlim.eventually (gt_mem_nhds hδ)).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max X 1, le_max_right _ _, fun w hw => ?_⟩
  obtain ⟨hlt, hw1⟩ := hX w (le_trans (le_max_left _ _) hw)
  have hwpos : 0 < w := by linarith
  have hceil : (⌈F * w / v0⌉₊ : ℝ) ≤ F * w / v0 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hKw : (K : ℝ) * 1 ≤ K * w := mul_le_mul_of_nonneg_left hw1 (Nat.cast_nonneg K)
  have hFw : F * w / v0 = F / v0 * w := by ring
  have harg : (K : ℝ) + ⌈F * w / v0⌉₊ ≤ c₁ * w := by
    rw [hc₁]
    nlinarith
  have hpos : 0 < (K : ℝ) + ⌈F * w / v0⌉₊ := by positivity
  have hlog : Real.log ((K : ℝ) + ⌈F * w / v0⌉₊) ≤ Real.log c₁ + Real.log w := by
    rw [← Real.log_mul (by linarith) hwpos.ne']
    exact Real.log_le_log hpos harg
  calc Real.log ((K : ℝ) + ⌈F * w / v0⌉₊) / w ≤ (Real.log c₁ + Real.log w) / w :=
        div_le_div_of_nonneg_right hlog hwpos.le
    _ = Real.log c₁ / w + Real.log w / w := add_div _ _ _
    _ < δ := hlt

/-! ## `log M / H → 0` -/

theorem tendsto_log_rowCount_div {m : ℕ} (K : ℕ) (hK : 0 < K) (v0 θ : ℚ) (q : Fin m → ℕ)
    (hv0 : 0 < v0) (hθ : 0 < θ) (hq : ∀ i, 2 ≤ q i) :
    Tendsto (fun H : ℝ => Real.log (MatrixCounting.rowCount K v0 θ q H) / H) atTop (𝓝 0) := by
  have hT := MatrixCounting.tendsto_rowCount_normalized K v0 θ q hv0 hθ hq
  set Lim := (K : ℝ) * (θ : ℝ) ^ m /
    (((m + 1).factorial : ℝ) * (v0 : ℝ) * ∏ i, MatrixArithmetic.logWeights q i) with hLim
  have hv0R : (0 : ℝ) < v0 := by exact_mod_cast hv0
  have hθR : (0 : ℝ) < θ := by exact_mod_cast hθ
  have hw : ∀ i, 0 < MatrixArithmetic.logWeights q i :=
    fun i => MatrixArithmetic.ceil_log_weight_pos (hq i)
  have hrc1 : ∀ H : ℝ, 0 < H → 1 ≤ MatrixCounting.rowCount K v0 θ q H := by
    intro H hH
    unfold MatrixCounting.rowCount
    exact_mod_cast MatrixArithmetic.actual_row_card_pos hK hv0R hθR hH hw
  have hLim0 : 0 ≤ Lim := by
    apply ge_of_tendsto hT
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    exact div_nonneg (le_trans zero_le_one (hrc1 H hH)) (pow_nonneg hH.le _)
  have hev : ∀ᶠ H : ℝ in atTop, MatrixCounting.rowCount K v0 θ q H / H ^ (m + 1) < Lim + 1 :=
    hT.eventually (gt_mem_nhds (by linarith))
  have hupper : Tendsto (fun H : ℝ => Real.log (Lim + 1) / H + ((m : ℝ) + 1) * (Real.log H / H))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun H : ℝ => Real.log (Lim + 1) / H) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun w : ℝ => Real.log w / w) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using h1.add (h2.const_mul ((m : ℝ) + 1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    exact div_nonneg (Real.log_nonneg (hrc1 H hH)) hH.le
  · filter_upwards [hev, eventually_gt_atTop (1 : ℝ)] with H h1 hH
    have hH0 : 0 < H := by linarith
    have hpow : 0 < H ^ (m + 1) := pow_pos hH0 _
    have hrc : MatrixCounting.rowCount K v0 θ q H ≤ (Lim + 1) * H ^ (m + 1) := by
      rw [div_lt_iff₀ hpow] at h1
      exact h1.le
    have hlog : Real.log (MatrixCounting.rowCount K v0 θ q H) ≤
        Real.log (Lim + 1) + ((m : ℝ) + 1) * Real.log H := by
      have := Real.log_le_log (lt_of_lt_of_le zero_lt_one (hrc1 H hH0)) hrc
      rw [Real.log_mul (by linarith) hpow.ne', Real.log_pow] at this
      push_cast at this
      linarith
    calc Real.log (MatrixCounting.rowCount K v0 θ q H) / H
        ≤ (Real.log (Lim + 1) + ((m : ℝ) + 1) * Real.log H) / H :=
          div_le_div_of_nonneg_right hlog hH0.le
      _ = Real.log (Lim + 1) / H + ((m : ℝ) + 1) * (Real.log H / H) := by ring

/-- The slack between the base library's margin `epsilon` and the gap `s(a − θ) − (1 − θ)`. -/
def slackOf {s Λ c R0 logDen : ℝ}
    (d : RationalLogReview.Parameters.FixedParameters s Λ c R0 logDen) : ℝ :=
  min (s * ((d.base.A : ℝ) * (1 - d.base.eta) - d.base.theta) - (1 - d.base.theta) - d.epsilon)
    (1 / 2)

/-- The parameter data of paper, §5: fixed parameters, the selected heights (as the base library's
denominators), the actual pairs `(aₙ, bₙ)` with `ℓ ∤ bₙ`, and the `ℓ`-adic approximations at exponent `s−1`
in the height weight, with s−1 as the approximation exponent. -/
structure MData (ℓ : ℕ) [Fact ℓ.Prime] (Ξ : ℚ_[ℓ]) (s Λ c logDen : ℝ) where
  sel : RationalLogReview.Parameters.SelectedParameters (0 : ℝ) s Λ c 1 logDen
  a : ℕ → ℤ
  b : ℕ → ℕ
  b_pos : ∀ n, 0 < b n
  b_ndvd : ∀ n, ¬ ℓ ∣ b n
  one : ∀ n, b n = 1
  height : ∀ n, ((sel.q n : ℕ) : ℤ) = max |a n| (b n : ℤ)
  approx : ∀ n, ‖(a n : ℚ_[ℓ]) - (b n : ℚ_[ℓ]) * Ξ‖ ≤
    Real.exp (-((s-1) * (⌈Real.log (sel.q n)⌉₊ : ℝ)))
  extra : ∀ n, Real.log ((sel.K : ℝ) + ⌈sel.F0 * (⌈Real.log (sel.q n)⌉₊ : ℝ) / (sel.v0 : ℝ)⌉₊) /
    (⌈Real.log (sel.q n)⌉₊ : ℝ) < slackOf sel.toFixedParameters / 2 / sel.m

theorem exists_mData (ℓ : ℕ) [Fact ℓ.Prime] (Ξ : ℚ_[ℓ]) (s Λ c logDen : ℝ) (hs : 2 < s)
    (hΛ : 0 < Λ) (hc : 0 < c) (hlogDen : 0 ≤ logDen)
    (hbad : ∀ X : ℝ, ∃ a : ℤ, ∃ b H : ℕ, 0 < b ∧ ¬ ℓ ∣ b ∧ b = 1 ∧ (H : ℤ) = max |a| (b : ℤ) ∧ 2 ≤ H ∧
      X < Real.log H ∧
      ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ ≤ Real.exp (-((s-1) * (⌈Real.log H⌉₊ : ℝ)))) :
    Nonempty (MData ℓ Ξ s Λ c logDen) := by
  classical
  obtain ⟨d⟩ := RationalLogReview.Parameters.exists_fixed_parameters s Λ c 1 logDen hs hΛ hc
    le_rfl hlogDen
  have hslack : 0 < slackOf d := lt_min (by linarith [d.epsilon_lt_gap]) (by norm_num)
  have hS : 0 ≤ RationalLogReview.Parameters.weightErrorCoefficient s d.base.theta 1 d.K :=
    RationalLogReview.Parameters.weightErrorCoefficient_nonneg s d.base.theta 1 d.K (by linarith)
      d.base.theta_pos le_rfl d.K_pos
  obtain ⟨X, hX, hXmargin⟩ := exists_uniform_weight_error_margin d.m Λ
    (RationalLogReview.Parameters.weightErrorCoefficient s d.base.theta 1 d.K) (d.epsilon / 3)
    hΛ hS (div_pos d.epsilon_pos (by norm_num))
  have hm : (0 : ℝ) < d.m := by exact_mod_cast d.m_pos
  obtain ⟨X', _hX'1, hX'⟩ := exists_log_margin d.K d.K_pos d.F0 d.v0 (slackOf d / 2 / d.m)
    d.F0_pos.le d.v0_pos (div_pos (half_pos hslack) hm)
  let Good : ℤ × ℕ → Prop := fun a => ∃ b : ℕ, 0 < b ∧ ¬ ℓ ∣ b ∧ b = 1 ∧ (a.2 : ℤ) = max |a.1| (b : ℤ) ∧
    ‖(a.1 : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ ≤ Real.exp (-((s-1) * (⌈Real.log a.2⌉₊ : ℝ)))
  have hgood : ∀ X : ℝ, ∃ a : ℤ × ℕ, Good a ∧ 2 ≤ a.2 ∧ X < Real.log a.2 := by
    intro X
    obtain ⟨a, b, H, hb, hndvd, hbone, hH, h2, hXH, happ⟩ := hbad X
    exact ⟨(a, H), ⟨b, hb, hndvd, hbone, hH, happ⟩, h2, hXH⟩
  obtain ⟨p, q, w, hw0, hwlog, happ, hw1, hgrowth⟩ :=
    MuBLog.Param.exists_normalized_good Good hgood (max X X')
      (OAI.PiExponentApprox.weightSeparationFactor d.m
        (interpolationSeparationConstant d.m d.sigma) d.w0 d.v0 d.base.theta)
  obtain ⟨wstar, hwstarX, hwstarLower, hwstarAttained⟩ :=
    exists_minimum_weight d.m d.m_pos (fun i : Fin d.m => w (i.val + 1)) (max X X')
      (fun i => (happ i.val).2.2)
  have hwstar : 0 < wstar :=
    lt_of_lt_of_le zero_lt_one (le_trans hX (le_trans (le_max_left _ _) hwstarX.le))
  let sel : RationalLogReview.Parameters.SelectedParameters (0 : ℝ) s Λ c 1 logDen := {
    toFixedParameters := d, p := fun _ => 0, q := q, w := w, wstar := wstar,
    w_zero := hw0, w_log := hwlog,
    approximations := fun n => ⟨(happ n).2.1, by
      simp only [Int.cast_zero, zero_div, sub_zero, abs_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _⟩,
    w_one_le := hw1, weight_growth := fun i hi _ => hgrowth i hi,
    wstar_pos := hwstar, wstar_lower := hwstarLower, wstar_attained := hwstarAttained,
    weight_margin := hXmargin wstar (fun i : Fin d.m => w (i.val + 1))
      (lt_of_le_of_lt (le_max_left _ _) hwstarX) hwstarLower }
  have hG : ∀ n, ∃ b : ℕ, 0 < b ∧ ¬ ℓ ∣ b ∧ b = 1 ∧ ((q n : ℕ) : ℤ) = max |p n| (b : ℤ) ∧
      ‖(p n : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ ≤ Real.exp (-((s-1) * (⌈Real.log (q n)⌉₊ : ℝ))) :=
    fun n => (happ n).1
  choose b hb using hG
  exact ⟨{
    sel := sel, a := p, b := b,
    b_pos := fun n => (hb n).1, b_ndvd := fun n => (hb n).2.1,
    one := fun n => (hb n).2.2.1,
    height := fun n => (hb n).2.2.2.1,
    approx := fun n => (hb n).2.2.2.2,
    extra := fun n => by
      have hXw : X' ≤ (⌈Real.log (q n)⌉₊ : ℝ) := by
        rw [← hwlog n]
        exact le_trans (le_max_right _ _) (happ n).2.2.le
      exact hX' _ hXw }⟩


end
end AHProof
