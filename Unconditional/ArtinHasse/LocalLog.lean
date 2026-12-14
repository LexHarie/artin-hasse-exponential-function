module
public import ArtinHasse.Approximation
public import Mathlib.RingTheory.PowerSeries.Log

@[expose] public section
noncomputable section
namespace ArtinHasse
open PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] {x : ℚ_[p]}

/-- The power-series logarithm on the principal units. -/
def unitLog (a : ℚ_[p]) := value (PowerSeries.log ℚ_[p]) (a-1)

lemma unitLog_one (p : ℕ) [Fact p.Prime] : unitLog (1 : ℚ_[p]) = 0 := by
  unfold unitLog value
  rw [sub_self, tsum_eq_single 0]
  · simp
  · intro i hi
    rw [zero_pow hi, mul_zero]

lemma log_coeff_le (p i : ℕ) [hp : Fact p.Prime] :
    ‖coeff i (PowerSeries.log ℚ_[p])‖ ≤ (i:ℝ) := by
  by_cases hi : i = 0
  · simp [hi]
  have h0 : (i:ℚ_[p]) ≠ 0 := by exact_mod_cast hi
  rw [coeff_log,ite_eq_right hi,map_div₀,map_pow,map_neg,map_one,map_natCast,norm_div,
    norm_pow,norm_neg,norm_one,one_pow,one_div,Padic.norm_eq_zpow_neg_valuation h0,
    Padic.valuation_natCast,zpow_neg,inv_inv,zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hi) (pow_padicValNat_dvd (p:=p) (n:=i))

lemma pow_coeff_zero {G : PowerSeries ℚ_[p]} (hg : constantCoeff G = 0)
    {n i : ℕ} (h : n < i) : coeff n (G ^ i) = 0 := by
  obtain ⟨B,hB⟩ := X_dvd_iff.mpr hg
  rw [hB,mul_pow,coeff_X_pow_mul',ite_eq_right (by omega)]

def logPart (x : ℚ_[p]) (n i : ℕ) :=
  coeff i (PowerSeries.log ℚ_[p]) * (coeff n ((correction ℚ_[p] p - 1)^i) * x^n)

lemma logPart_zero (x : ℚ_[p]) {i n : ℕ} (h : n < i) : logPart x n i = 0 := by
  have h0 : constantCoeff (correction ℚ_[p] p - 1) = 0 := by
    rw [map_sub, correction_zero, map_one,sub_self]
  rw [logPart, pow_coeff_zero h0 h, zero_mul, mul_zero]

lemma logPart_summable (hx : ‖x‖ < 1) : Summable (Function.uncurry (logPart x)) := by
  have hzero (n i : ℕ) (hi : i ∉ Finset.range (n+1)) : ‖logPart x n i‖ = 0 := by
    rw [logPart_zero x (Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)),norm_zero]
  apply Summable.of_norm
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun n => ?_,?_⟩
  · exact summable_of_ne_finset_zero (hzero n)
  have hr : ‖‖x‖‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hs : Summable (fun n : ℕ => (n:ℝ)^2*‖x‖^n + n*‖x‖^n) := by
    simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 2 hr).add
      (summable_pow_mul_geometric_of_norm_lt_one 1 hr)
  apply Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) _ hs
  intro n
  change (∑' i, ‖logPart x n i‖) ≤ _
  rw [tsum_eq_sum (hzero n)]
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), (n:ℝ)*‖x‖^n := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨B,hB,_⟩ := lift_correction p
      have hG : (correction ℚ_[p] p - 1)^i = map (inc p) ((B-1)^i) := by
        rw [map_pow,map_sub,hB,map_one]
      rw [logPart,norm_mul,norm_mul,hG,coeff_map,norm_pow]
      apply mul_le_mul ((log_coeff_le p i).trans (Nat.cast_le.mpr (Nat.le_of_lt_succ
        (Finset.mem_range.mp hi)))) _ (by positivity) (by positivity)
      exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]; ring

lemma logPart_row (x : ℚ_[p]) (n : ℕ) :
    ∑' i, logPart x n i = coeff n X * (x * -(p:ℚ_[p]))^n := by
  have he : correction ℚ_[p] p - 1 =
      rescale (-(p:ℚ_[p])) (PowerSeries.exp ℚ_[p] - 1) := by
    rw [map_sub,map_one]
    congr 1
    ext m
    rw [correction,coeff_mk,coeff_rescale,coeff_exp,map_div₀,map_one,map_natCast,mul_one_div]
  have ht := congrArg (coeff (R:=ℚ_[p]) n) (subst_log_exp_sub_one ℚ_[p])
  rw [coeff_subst' HasSubst.exp_sub_one, finsum_eq_sum_of_support_subset _ (s:=Finset.range (n+1))] at ht
  · rw [tsum_eq_sum (s:=Finset.range (n+1)) (fun i hi =>
      logPart_zero x (Nat.le_of_not_lt (mt Finset.mem_range.mpr hi))), ←ht,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [logPart,he,← map_pow,coeff_rescale,smul_eq_mul,mul_pow]
    ring
  · intro i hi
    by_contra h
    have hh : n < i := Nat.le_of_not_lt (mt Finset.mem_range.mpr h)
    exact hi (by dsimp only; rw [pow_coeff_zero (G:=PowerSeries.exp ℚ_[p]-1) (by simp) hh,smul_zero])

lemma small_exp (hx : ‖x‖ < 1) : ‖pExp (x * -(p:ℚ_[p])) - 1‖ < 1 := by
  obtain ⟨B,hB,_⟩ := lift_correction p
  have hs := (abs_summable hx B).of_norm
  rw [hB] at hs
  rw [←correction_value, value, hs.tsum_eq_zero_add, coeff_zero_eq_constantCoeff_apply,
    correction_zero,pow_zero,mul_one,add_sub_cancel_left]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le ?_) hx
  intro n
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (by positivity)
    (correction_small (Nat.succ_pos n)).le).trans
    (pow_le_of_le_one (norm_nonneg _) hx.le (by omega))

theorem log_exp_small (hx : ‖x‖ < 1) :
    unitLog (pExp (x * -(p:ℚ_[p]))) = x * -(p:ℚ_[p]) := by
  obtain ⟨B,hB,_⟩ := lift_correction p
  have hG : map (inc p) (B-1) = correction ℚ_[p] p - 1 := by rw [map_sub,hB,map_one]
  have hV : value (map (inc p) (B-1)) x = pExp (x * -(p:ℚ_[p])) - 1 := by
    rw [hG, ← correction_value, ← value_one x]
    have ha := (abs_summable hx B).of_norm
    rw [hB] at ha
    have hb := (abs_summable hx 1).of_norm
    rw [map_one] at hb
    unfold value
    rw [← ha.tsum_sub hb]
    exact tsum_congr fun n => by rw [map_sub,sub_mul]
  unfold unitLog
  rw [← hV]
  calc
    _ = ∑' i, ∑' n, logPart x n i := by
      unfold value
      apply tsum_congr
      intro i
      rw [← value, ← value_pow hx,hG]
      unfold logPart value
      rw [tsum_mul_left]
    _ = ∑' n, ∑' i, logPart x n i := (logPart_summable hx).tsum_comm
    _ = _ := by
      simp_rw [logPart_row]
      rw [tsum_eq_single 1]
      · simp
      · intro n hn
        rw [coeff_X,ite_eq_right hn,zero_mul]

theorem exp_small_nat_mul (hx : ‖x‖ < 1) (k : ℕ) :
    pExp (((k:ℚ_[p])*x) * -(p:ℚ_[p])) = pExp (x * -(p:ℚ_[p]))^k := by
  obtain ⟨B,hB,_⟩ := lift_correction p
  rw [← correction_value,← correction_value,← hB,← value_pow hx,hB,correction_pow]
  unfold value
  apply tsum_congr
  intro n
  rw [coeff_rescale,mul_pow]
  ring

lemma small_form {z : ℚ_[p]} (hz : ‖z‖ ≤ ‖(p:ℚ_[p])‖^2) :
    ∃ x : ℚ_[p], ‖x‖ < 1 ∧ z = x * -(p:ℚ_[p]) := by
  have hp0 : (p:ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  refine ⟨z / -(p:ℚ_[p]),?_, (div_mul_cancel₀ z (neg_ne_zero.mpr hp0)).symm⟩
  rw [norm_div,norm_neg,div_lt_one (norm_pos_iff.mpr hp0)]
  rw [sq] at hz
  exact hz.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hp0) Padic.norm_p_lt_one)

theorem local_inverse {z : ℚ_[p]} (hz : ‖z‖ ≤ ‖(p:ℚ_[p])‖^2) :
    ‖pExp z - 1‖ < 1 ∧ unitLog (pExp z) = z ∧
    ∀ k : ℕ, pExp ((k:ℚ_[p])*z) = pExp z ^ k := by
  obtain ⟨x,hx,rfl⟩ := small_form hz
  exact ⟨small_exp hx, log_exp_small hx, fun k => by rw [← mul_assoc,exp_small_nat_mul hx]⟩

end ArtinHasse
