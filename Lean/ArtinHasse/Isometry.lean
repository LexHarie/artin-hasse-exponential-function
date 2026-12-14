module

public import ArtinHasse.Values
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Ultra

@[expose] public section

/-! The open-disc isometry and existence of the inverse in Q_p. -/
noncomputable section
namespace ArtinHasse
open PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] {x y : ℚ_[p]} {r : ℝ}

lemma AH_one : coeff (R := ℚ_[p]) 1 (AH ℚ_[p] p) = 1 := by
  have h := congrArg (coeff (R := ℚ_[p]) 1) (AH_eq hp.out.two_le (K:=ℚ_[p]))
  have hc : coeff (R := ℚ_[p]) 1 (lacunary ℚ_[p] p) = 1 := by
    simpa using coeff_power (K:=ℚ_[p]) p 0
  rw [eul_coeff, coeff_one_mul, lacunary_zero hp.out.two_le, AH_zero, hc] at h
  simpa using h

lemma power_estimate (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (n : ℕ) :
    ‖x^(n+1) - y^(n+1)‖ ≤ r^n * ‖x-y‖ := by
  have hr := (norm_nonneg x).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1+1) - y^(n+1+1) =
      x * (x^(n+1)-y^(n+1)) + y^(n+1) * (x-y) by ring]
    apply le_trans (Padic.nonarchimedean _ _)
    rw [norm_mul, norm_mul, norm_pow]
    apply max_le
    · rw [pow_succ' r, mul_assoc]
      exact mul_le_mul hx ih (norm_nonneg _) hr
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _)

lemma E_zero : E (0 : ℚ_[p]) = 1 := by
  unfold E value
  rw [tsum_eq_single 0]
  · rw [coeff_zero_eq_constantCoeff_apply, AH_zero, pow_zero, mul_one]
  · intro n hn
    rw [zero_pow hn, mul_zero]

lemma E_tail (hx : ‖x‖ < 1) :
    E x = 1 + x + ∑' n : ℕ, coeff (R := ℚ_[p]) (n+2) (AH ℚ_[p] p) * x^(n+2) := by
  have h := (summable_AH_iff x).mpr hx
  have h1 := (summable_nat_add_iff 1).mpr h
  unfold E value
  rw [h.tsum_eq_zero_add, h1.tsum_eq_zero_add, coeff_zero_eq_constantCoeff_apply, AH_zero,
    pow_zero, mul_one, Nat.zero_add, AH_one, one_mul, pow_one, add_assoc]

theorem E_remainder (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hr : r < 1) :
    ‖E x - E y - (x-y)‖ ≤ r * ‖x-y‖ := by
  have hx' := hx.trans_lt hr
  have hy' := hy.trans_lt hr
  have hs := (summable_nat_add_iff 2).mpr ((summable_AH_iff x).mpr hx')
  have ht := (summable_nat_add_iff 2).mpr ((summable_AH_iff y).mpr hy')
  rw [E_tail hx', E_tail hy', show ∀ a b : ℚ_[p], 1+x+a-(1+y+b)-(x-y) = a-b by
    intros; ring, ← hs.tsum_sub ht]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro n
  rw [← mul_sub, norm_mul, norm_coeff_AH]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _))
  apply le_trans (power_estimate hx hy (n+1))
  exact mul_le_mul_of_nonneg_right
    (pow_le_of_le_one ((norm_nonneg x).trans hx) hr.le n.succ_ne_zero) (norm_nonneg _)

theorem E_isometry (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖E x - E y‖ = ‖x-y‖ := by
  by_cases h : x = y
  · simp [h]
  have hr := max_lt hx hy
  have hb := E_remainder (le_max_left _ _) (le_max_right _ _) hr
  have hlt := hb.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr h)) hr)
  exact (congrArg norm (sub_add_cancel (E x - E y) (x-y))).symm.trans
    ((Padic.add_eq_max_of_ne hlt.ne).trans (max_eq_right hlt.le))

/-- The inverse on 1 + pℤ_p, proved by contraction on the closed ball
of radius ‖w-1‖. This also works for the radius-zero ball. -/
theorem E_inverse (w : ℚ_[p]) (hw : ‖w-1‖ < 1) :
    ∃! x : ℚ_[p], ‖x‖ < 1 ∧ E x = w := by
  let r := ‖w-1‖
  let S := Metric.closedBall (0 : ℚ_[p]) r
  let f : ℚ_[p] → ℚ_[p] := fun x => w - (E x - x)
  have hr : 0 ≤ r := norm_nonneg _
  have hS (x : ℚ_[p]) : x ∈ S ↔ ‖x‖ ≤ r := by
    rw [show S = Metric.closedBall _ _ from rfl, Metric.mem_closedBall, dist_eq_norm, sub_zero]
  have h0 : (0 : ℚ_[p]) ∈ S := Metric.mem_closedBall_self hr
  have hdiff (x y : ℚ_[p]) (hx : x ∈ S) (hy : y ∈ S) :
      ‖f x - f y‖ ≤ r * ‖x-y‖ := by
    rw [show f x - f y = -(E x - E y - (x-y)) by unfold f; ring, norm_neg]
    exact E_remainder ((hS _).mp hx) ((hS _).mp hy) hw
  have hm : Set.MapsTo f S S := by
    intro x hx
    apply (hS (f x)).mpr
    have hb := hdiff x 0 hx h0
    rw [sub_zero] at hb
    rw [← sub_add_cancel (f x) (f 0)]
    apply le_trans (Padic.nonarchimedean _ _)
    apply max_le
    · exact hb.trans (mul_le_of_le_one_right hr (((hS x).mp hx).trans hw.le))
    · simp [f, E_zero, r]
  have hc : ContractingWith (⟨r,hr⟩ : NNReal) (hm.restrict f S S) := by
    refine ⟨NNReal.coe_lt_one.mp hw, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (f x.val) (f y.val) ≤ r * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    exact hdiff _ _ x.property y.property
  obtain ⟨x,hx,he,_⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hm hc h0 (edist_ne_top _ _)
  have hx' := ((hS x).mp hx).trans_lt hw
  have he' : E x = w := by
    change w - (E x - x) = x at he
    have hh : w - E x + x = x := by rwa [sub_sub_eq_add_sub, add_sub_right_comm] at he
    exact (sub_eq_zero.mp (add_right_cancel (hh.trans (zero_add x).symm))).symm
  refine ⟨x, ⟨hx', he'⟩, ?_⟩
  rintro y ⟨hy,hy'⟩
  have h := E_isometry hy hx'
  rw [hy', he', sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp h.symm)

end ArtinHasse
