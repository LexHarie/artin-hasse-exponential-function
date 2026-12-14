module
public import ArtinHasse.Exponential
public import ArtinHasse.Values
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace ArtinHasse
open PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] {x : ℚ_[p]}

/-- The ordinary exponential, evaluated by its defining sum. -/
def pExp (t : ℚ_[p]) := ∑' i : ℕ, t^i / (i.factorial:ℚ_[p])

def ell (p : ℕ) [Fact p.Prime] := value (logAH ℚ_[p] p) (p:ℚ_[p])

lemma logTerm (j : ℕ) :
    coeff (p^j) (logAH ℚ_[p] p) * (p:ℚ_[p])^(p^j) = (p:ℚ_[p])^(p^j-j) := by
  have ht : j < p^j := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.out.two_le _)
  rw [logAH, coeff_mk, coeff_power, Nat.cast_pow, one_div, inv_mul_eq_div, div_eq_mul_inv,
    ← pow_sub₀ _ (by exact_mod_cast hp.out.ne_zero : (p:ℚ_[p]) ≠ 0) ht.le]

lemma log_decay (hx : ‖x‖ = ‖(p:ℚ_[p])‖) (n : ℕ) :
    ‖coeff n (logAH ℚ_[p] p) * x^n‖ ≤ (Real.sqrt ‖(p:ℚ_[p])‖)^n := by
  classical
  by_cases h : ∃ j : ℕ, p^j = n
  · obtain ⟨j,rfl⟩ := h
    have ht : 2*j ≤ p^j := (Nat.mul_le_pow (by decide : 2 ≠ 1) j).trans (Nat.pow_le_pow_left hp.out.two_le _)
    rw [norm_mul, norm_pow, hx, ← norm_pow, ← norm_mul, logTerm, norm_pow]
    rw [← sq_le_sq₀ (by positivity) (by positivity), pow_right_comm _ (p^j) 2,
      Real.sq_sqrt (norm_nonneg _), ← pow_mul]
    exact pow_le_pow_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le (by omega)
  · rw [logAH,coeff_mk,lacunary,coeff_mk,ite_eq_right h,zero_div,zero_mul,norm_zero]
    positivity

lemma log_power_decay (hx : ‖x‖ = ‖(p:ℚ_[p])‖) (i n : ℕ) :
    ‖coeff n (logAH ℚ_[p] p ^ i) * x^n‖ ≤ (Real.sqrt ‖(p:ℚ_[p])‖)^n := by
  induction i generalizing n with
  | zero =>
    rw [pow_zero,coeff_one]
    split
    · subst n; simp
    · rw [zero_mul,norm_zero]; positivity
  | succ i ih =>
    rw [pow_succ, coeff_mul, Finset.sum_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
    rintro ⟨a,b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    change a+b=n at hab
    dsimp only
    rw [← hab, pow_add, mul_mul_mul_comm, norm_mul, pow_add]
    exact mul_le_mul (ih a) (log_decay hx b) (norm_nonneg _) (by positivity)

lemma sqrt_p_small : Real.sqrt ‖(p:ℚ_[p])‖ < 1 := by
  rw [← sq_lt_sq₀ (by positivity) (by positivity), Real.sq_sqrt (norm_nonneg _), one_pow]
  exact Padic.norm_p_lt_one

lemma log_power_sum (hx : ‖x‖ = ‖(p:ℚ_[p])‖) (i : ℕ) :
    Summable (fun n => ‖coeff n (logAH ℚ_[p] p ^ i) * x^n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (log_power_decay hx i)
    (summable_geometric_of_lt_one (Real.sqrt_nonneg _) sqrt_p_small)

lemma value_log_pow (hx : ‖x‖ = ‖(p:ℚ_[p])‖) (i : ℕ) :
    value (logAH ℚ_[p] p ^ i) x = value (logAH ℚ_[p] p) x ^ i := by
  induction i with
  | zero => rw [pow_zero,pow_zero,value_one]
  | succ i ih =>
    rw [pow_succ,pow_succ,← ih]
    have h := log_power_sum hx 1
    rw [pow_one] at h
    unfold value
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (log_power_sum hx i) h]
    apply tsum_congr
    intro n
    rw [coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    change a+b=n at hab
    dsimp only
    rw [← hab, pow_add, mul_mul_mul_comm]

def component (x : ℚ_[p]) (n i : ℕ) :=
  ((p:ℚ_[p])^i / (i.factorial:ℚ_[p])) * (coeff n (logAH ℚ_[p] p ^ i) * x^n)

lemma component_zero (x : ℚ_[p]) {i n : ℕ} (h : n < i) : component x n i = 0 := by
  have hz : constantCoeff (logAH ℚ_[p] p) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, logAH, coeff_mk, Nat.cast_zero, div_zero]
  obtain ⟨B,hB⟩ := X_dvd_iff.mpr hz
  rw [component,hB,mul_pow,coeff_X_pow_mul',ite_eq_right (by omega),zero_mul,mul_zero]

lemma component_sum (hx : ‖x‖ = ‖(p:ℚ_[p])‖) :
    Summable (Function.uncurry (component x)) := by
  let r := Real.sqrt ‖(p:ℚ_[p])‖
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have ht : r < 1 := sqrt_p_small
  have hzero (n i : ℕ) (hi : i ∉ Finset.range (n+1)) : ‖component x n i‖ = 0 := by
    rw [component_zero x (show n < i from Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)),norm_zero]
  apply Summable.of_norm
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun n => ?_,?_⟩
  · exact summable_of_ne_finset_zero (hzero n)
  have hsum : Summable (fun n : ℕ => (n+1:ℝ) * r^n) := by
    have hs := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg hr])
    simpa only [pow_one,add_mul,one_mul] using hs.add (summable_geometric_of_lt_one hr ht)
  apply Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun _ => norm_nonneg _)) _ hsum
  intro n
  change (∑' i, ‖component x n i‖) ≤ _
  rw [tsum_eq_sum (hzero n)]
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), r^n := by
      apply Finset.sum_le_sum
      intro i _
      have hc : ‖(p:ℚ_[p])^i / (i.factorial:ℚ_[p])‖ ≤ 1 := by
        by_cases hi : i = 0
        · simp [hi]
        have hh := (correction_small (p:=p) (Nat.pos_of_ne_zero hi)).le
        rw [correction, coeff_mk, norm_div, norm_pow,norm_neg] at hh
        rwa [norm_div,norm_pow]
      rw [component,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (log_power_decay hx i n)
    _ = _ := by simp


lemma series_pth : AH ℚ_[p] p ^ p = formalExp (C (p:ℚ_[p]) * logAH ℚ_[p] p) := by
  apply unique_solution (A:= C (p:ℚ_[p]) * lacunary ℚ_[p] p) _ _ (eul_pow hp.out.pos (AH_eq hp.out.two_le))
  · have h0 : constantCoeff (C (p:ℚ_[p]) * logAH ℚ_[p] p) = 0 := by
      rw [map_mul, ← coeff_zero_eq_constantCoeff_apply (logAH ℚ_[p] p), logAH,
        coeff_mk,Nat.cast_zero,div_zero,mul_zero]
    rw [formalExp_eul h0, eul_mul, logAH_eul hp.out.two_le]
    simp [eul]
  · rw [map_mul,lacunary_zero hp.out.two_le,mul_zero]
  · rw [map_pow,AH_zero,one_pow,← coeff_zero_eq_constantCoeff_apply,formalExp,coeff_mk]
    simp [partialExp]

/-- Taking the p-th power before evaluating allows p = 2 as well. -/
theorem E_pow_eq_exp (hx : ‖x‖ = ‖(p:ℚ_[p])‖) :
    E x ^ p = pExp ((p:ℚ_[p]) * value (logAH ℚ_[p] p) x) := by
  unfold E
  rw [← lift_AH, ← value_pow (hx.trans_lt Padic.norm_p_lt_one), lift_AH, series_pth]
  calc
    _ = ∑' n, ∑' i, component x n i := by
      unfold value
      apply tsum_congr
      intro n
      rw [tsum_eq_sum (s:=Finset.range (n+1)) (fun i hi =>
        component_zero x (Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)))]
      rw [formalExp,coeff_mk,partialExp,map_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, ← map_pow, coeff_C_mul, coeff_C_mul, component]
      ring
    _ = ∑' i, ∑' n, component x n i := (component_sum hx).tsum_comm.symm
    _ = _ := by
      unfold pExp
      apply tsum_congr
      intro i
      unfold component
      rw [tsum_mul_left, ← value, value_log_pow hx, mul_pow, div_mul_eq_mul_div]

lemma twist_log {z : ℚ_[p]} (hz : z^p = z) :
    value (logAH ℚ_[p] p) (z*p) = z * ell p := by
  classical
  have he (j : ℕ) : z^(p^j) = z := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih,hz]
  unfold ell value
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : ∃ j : ℕ, p^j = n
  · obtain ⟨j,rfl⟩ := hn
    rw [mul_pow, he]
    ring
  · rw [logAH,coeff_mk,lacunary,coeff_mk,ite_eq_right hn,zero_div,zero_mul,zero_mul,mul_zero]

lemma correction_value (x : ℚ_[p]) :
    value (correction ℚ_[p] p) x = pExp (x * -(p:ℚ_[p])) := by
  unfold value pExp
  apply tsum_congr
  intro i
  rw [correction,coeff_mk,div_mul_eq_mul_div,mul_pow,mul_comm]

lemma ell_bound (p : ℕ) [hp : Fact p.Prime] : ‖ell p‖ ≤ ‖(p:ℚ_[p])‖ := by
  classical
  unfold ell value
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro n
  by_cases hn : ∃ j : ℕ, p^j = n
  · obtain ⟨j,rfl⟩ := hn
    have ht : j < p^j := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.out.two_le _)
    rw [logTerm,norm_pow]
    exact pow_le_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le (by omega)
  · rw [logAH,coeff_mk,lacunary,coeff_mk,ite_eq_right hn,zero_div,zero_mul,norm_zero]
    positivity

end ArtinHasse
