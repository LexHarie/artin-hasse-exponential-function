import ArtinHasse.Approximation
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-! The logarithm evaluated at a positive power of the prime. -/

noncomputable section
namespace ArtinHasse
open PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] {x : ℚ_[p]}

namespace PrimePowers

/- The bounds at p dominate the series on the whole closed ball of radius |p|. -/
private lemma powerSum (hx : ‖x‖ ≤ ‖(p:ℚ_[p])‖) (i : ℕ) :
    Summable (fun n => ‖coeff n (logAH ℚ_[p] p ^ i) * x^n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (log_power_sum (p:=p) (x:=(p:ℚ_[p])) rfl i)
  intro n
  rw [norm_mul, norm_pow, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) (norm_nonneg _)

private lemma doubleSum (hx : ‖x‖ ≤ ‖(p:ℚ_[p])‖) :
    Summable (Function.uncurry (component x)) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_zero_iff_norm_tendsto_zero.mp
      (component_sum (p:=p) (x:=(p:ℚ_[p])) rfl).tendsto_cofinite_zero))
  rintro ⟨n,i⟩
  simp only [Function.uncurry, component, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) (norm_nonneg _))
    (norm_nonneg _)


private lemma valuePower (hx : ‖x‖ ≤ ‖(p:ℚ_[p])‖) (i : ℕ) :
    value (logAH ℚ_[p] p ^ i) x = value (logAH ℚ_[p] p) x ^ i := by
  induction i with
  | zero => rw [pow_zero,pow_zero,value_one]
  | succ i ih =>
    rw [pow_succ,pow_succ,← ih]
    have h := powerSum hx 1
    rw [pow_one] at h
    unfold value
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (powerSum hx i) h]
    apply tsum_congr
    intro n
    rw [coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    change a+b=n at hab
    dsimp only
    rw [← hab, pow_add, mul_mul_mul_comm]


/-- The scaled exponential identity on the entire closed ball, including p = 2. -/
theorem exp_identity (hx : ‖x‖ ≤ ‖(p:ℚ_[p])‖) :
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
    _ = ∑' i, ∑' n, component x n i := (doubleSum hx).tsum_comm.symm
    _ = _ := by
      unfold pExp
      apply tsum_congr
      intro i
      unfold component
      rw [tsum_mul_left, ← value, valuePower hx, mul_pow, div_mul_eq_mul_div]

/- For r = t+1, the j-th exponent equals r*p^j - j. Keeping the
   extra term separate makes its cancellation in the gap immediate. -/
def exponent (p t j : ℕ) := p^j-j + t*p^j

def approx (p t m : ℕ) := ∑ j ∈ Finset.range (m+1), p^(exponent p t j)

def logarithm (p : ℕ) [Fact p.Prime] (t : ℕ) :=
  value (logAH ℚ_[p] p) ((p:ℚ_[p])^(t+1))

lemma inBall (t : ℕ) : ‖(p:ℚ_[p])^(t+1)‖ ≤ ‖(p:ℚ_[p])‖ := by
  rw [norm_pow]
  exact pow_le_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le (by omega)

lemma term (t j : ℕ) :
    coeff (p^j) (logAH ℚ_[p] p) * ((p:ℚ_[p])^(t+1))^(p^j) =
      (p:ℚ_[p])^exponent p t j := by
  rw [pow_succ _ t, mul_comm ((p:ℚ_[p])^t), mul_pow, ← mul_assoc, logTerm,
    ← pow_mul, ← pow_add]
  rfl

lemma series (t : ℕ) :
    HasSum (fun j : ℕ => (p:ℚ_[p])^(exponent p t j)) (logarithm p t) := by
  classical
  have hi : Function.Injective (fun j : ℕ => p^j) :=
    (pow_right_strictMono₀ hp.out.one_lt).injective
  have hh := powerSum (inBall (p:=p) t) 1
  rw [pow_one] at hh
  have hb := hh.of_norm.comp_injective hi
  simp only [Function.comp_def, term] at hb
  unfold logarithm value
  rw [← hi.tsum_eq]
  · simp_rw [term]; exact hb.hasSum
  intro n hn
  by_contra h
  exact hn (by dsimp only; rw [logAH, coeff_mk, lacunary, coeff_mk,
    ite_eq_right (show ¬∃ j : ℕ, p^j=n from h), zero_div, zero_mul])

lemma monoExp (t : ℕ) : Monotone (exponent p t) :=
  fun _ _ h => Nat.add_le_add (index_mono h)
    (Nat.mul_le_mul_left t (Nat.pow_le_pow_right hp.out.pos h))

lemma log_bound (t : ℕ) : ‖logarithm p t‖ ≤ ‖(p:ℚ_[p])‖ := by
  rw [← (series (p:=p) t).tsum_eq]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro j
  rw [norm_pow]
  have h := monoExp (p:=p) t (Nat.zero_le j)
  have h0 : 1 ≤ exponent p t 0 := by simp [exponent]
  exact pow_le_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le (by omega)

lemma error (t m : ℕ) :
    ‖logarithm p t - (approx p t m:ℚ_[p])‖ ≤ ‖(p:ℚ_[p])‖^exponent p t (m+1) := by
  have hh := (series (p:=p) t).summable.sum_add_tsum_nat_add (m+1)
  rw [(series t).tsum_eq] at hh
  rw [← hh, approx, Nat.cast_sum]
  simp only [Nat.cast_pow, add_sub_cancel_left]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro j
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le
    (monoExp t (Nat.le_add_left _ _))

lemma approx_bounds (t m : ℕ) :
    partialL p m ≤ approx p t m ∧ approx p t m ≤ 2*p^(exponent p t m) := by
  constructor
  · exact Finset.sum_le_sum fun j _ => Nat.pow_le_pow_right hp.out.pos (Nat.le_add_right _ _)
  calc
    approx p t m ≤ partialL p m * p^(t*p^m) := by
      rw [partialL, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      have h : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [← pow_add]
      exact Nat.pow_le_pow_right hp.out.pos (Nat.add_le_add_left
        (Nat.mul_le_mul_left t (Nat.pow_le_pow_right hp.out.pos h)) _)
    _ ≤ (2*p^(p^m-m)) * p^(t*p^m) := Nat.mul_le_mul_right _ (partialL_le m)
    _ = _ := by rw [mul_assoc, ← pow_add]; rfl

lemma gap (t : ℕ) {C m : ℕ} (hm : C+2*p+1 < m) :
    C + (exponent p t m + 2)*p < exponent p t (m+1) := by
  have h := index_gap (p:=p) hm
  unfold exponent
  rw [show p^m-m + t*p^m + 2 = p^m-m+2 + t*p^m by omega, Nat.add_mul,
    mul_assoc t, ← pow_succ, ← add_assoc]
  exact Nat.add_lt_add_right h _

/-- Integer approximations at every input p^(t+1), including the endpoint p = 2. -/
theorem approximations (t : ℕ) :
    GoodApproximations ((p:ℚ_[p]) * logarithm p t) := by
  intro C N
  let m := C+2*p+2+N
  let A := p * approx p t m
  obtain ⟨lower,upper⟩ := approx_bounds (p:=p) t m
  have hA : N < A := calc
    N < m := by unfold m; omega
    _ ≤ partialL p m := partialL_strict.id_le _
    _ ≤ approx p t m := lower
    _ ≤ A := Nat.le_mul_of_pos_left _ hp.out.pos
  have hB : A ≤ p^(exponent p t m+2) := calc
    A ≤ p * (2*p^(exponent p t m)) := Nat.mul_le_mul_left p upper
    _ ≤ p * (p*p^(exponent p t m)) := Nat.mul_le_mul_left p (Nat.mul_le_mul_right _ hp.out.two_le)
    _ = p^(exponent p t m+2) := by rw [pow_add p (exponent p t m) 2, sq]; ring
  refine ⟨A,hA,?_⟩
  let a := exponent p t m+2
  let b := exponent p t (m+1)
  have hg : C + a*p < b := gap t (by unfold m; omega)
  have hE : ‖(p:ℚ_[p]) * logarithm p t - A‖ ≤ ‖(p:ℚ_[p])‖^b := by
    unfold A
    rw [Nat.cast_mul, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) Padic.norm_p_lt_one.le).trans (error t m)
  have hP : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hD : (A:ℝ)^p ≤ (p:ℝ)^(a*p) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hB) _
  apply (mul_le_mul hE hD (by positivity) (by positivity)).trans_lt
  have ht := pow_right_strictAnti₀ (show 0 < ‖(p:ℚ_[p])‖ by rw [Padic.norm_p]; positivity)
    Padic.norm_p_lt_one hg
  apply (mul_lt_mul_of_pos_right ht (show 0 < (p:ℝ)^(a*p) by positivity)).trans_eq
  dsimp only
  rw [pow_add, mul_assoc, Padic.norm_p, inv_pow, inv_pow, inv_mul_cancel₀ (by positivity), mul_one]

end PrimePowers
end ArtinHasse
