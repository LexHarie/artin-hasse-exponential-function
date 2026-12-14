module

public import ArtinHasse.Reduction
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

/-! Evaluating the identity inside the open unit disc. We never substitute
a p-adic number into a composed exponential without checking convergence. -/
noncomputable section
namespace ArtinHasse
open PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] {t : ℚ_[p]}

/-- Evaluation by summation, used only where the sum converges. -/
def value (F : PowerSeries ℚ_[p]) (t : ℚ_[p]) :=
  ∑' n : ℕ, coeff (R := ℚ_[p]) n F * t^n

def E (t : ℚ_[p]) := value (AH ℚ_[p] p) t

lemma abs_summable (ht : ‖t‖ < 1) (A : PowerSeries ℤ_[p]) :
    Summable (fun n : ℕ => ‖coeff (R := ℚ_[p]) n (map (inc p) A) * t^n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_
    (summable_geometric_of_lt_one (norm_nonneg t) ht)
  intro n
  rw [norm_mul, norm_pow, coeff_map]
  exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)

lemma value_one (t : ℚ_[p]) : value 1 t = 1 := by
  unfold value
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    rw [coeff_one, ite_eq_right hn, zero_mul]

lemma value_mul (ht : ‖t‖ < 1) (A B : PowerSeries ℤ_[p]) :
    value (map (inc p) A * map (inc p) B) t =
      value (map (inc p) A) t * value (map (inc p) B) t := by
  unfold value
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (abs_summable ht A) (abs_summable ht B)]
  apply tsum_congr
  intro n
  rw [coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  change i+j=n at hij
  dsimp only
  rw [← hij, pow_add]
  ring

lemma value_pow (ht : ‖t‖ < 1) (A : PowerSeries ℤ_[p]) (k : ℕ) :
    value ((map (inc p) A)^k) t = (value (map (inc p) A) t)^k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, value_one]
  | succ k ih =>
    rw [pow_succ, ← map_pow, value_mul ht, map_pow, ih, pow_succ]

theorem E_ne_zero (ht : ‖t‖ < 1) : E t ≠ 0 := by
  have hz : constantCoeff (R := ℤ_[p]) (integralAH p) = 1 := by
    apply PadicInt.ext
    change inc p _ = inc p 1
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_map, lift_AH,
        coeff_zero_eq_constantCoeff_apply, AH_zero, map_one]
  have hu : IsUnit (integralAH p) := isUnit_iff_constantCoeff.mpr (by rw [hz]; exact isUnit_one)
  obtain ⟨B,hB⟩ := hu.exists_right_inv
  have hv := value_mul ht (integralAH p) B
  rw [← map_mul, hB, map_one, value_one, lift_AH] at hv
  intro h
  rw [show value _ t = 0 from h, zero_mul] at hv
  exact one_ne_zero hv

lemma value_dilate (F : PowerSeries ℚ_[p]) (t : ℚ_[p]) :
    value (dilate p F) t = value F (t^p) := by
  have hi : Function.Injective (fun n : ℕ => p*n) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.out.pos h
  unfold value
  rw [← hi.tsum_eq]
  · apply tsum_congr
    intro n
    rw [dilate_coeff, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.out.pos, pow_mul]
  · intro n hn
    by_contra h
    have hd : ¬p ∣ n := fun ⟨k,hk⟩ => h ⟨k,hk.symm⟩
    exact hn (by dsimp only; rw [dilate_coeff, ite_eq_right hd, zero_mul])

theorem E_functional (ht : ‖t‖ < 1) :
    E (t^p) = E t ^ p * value (correction ℚ_[p] p) t := by
  obtain ⟨B,hB,_⟩ := lift_correction p
  unfold E
  rw [← value_dilate, AH_functional hp.out.two_le, ← hB, ← lift_AH,
      ← map_pow, value_mul ht, map_pow, value_pow ht]

/-- A single external transcendence input will suffice for all the orbits. -/
def expNegPSq (p : ℕ) [Fact p.Prime] : ℚ_[p] :=
  ∑' n : ℕ, (-(p : ℚ_[p])^2)^n / (n.factorial : ℚ_[p])

lemma correction_at_p (p : ℕ) [Fact p.Prime] :
    value (correction ℚ_[p] p) (p : ℚ_[p]) = expNegPSq p := by
  unfold value expNegPSq
  apply tsum_congr
  intro n
  rw [correction, coeff_mk, div_mul_eq_mul_div, ← mul_pow, neg_mul, ← sq]

lemma correction_pow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    correction ℚ_[p] p ^ k = rescale (k : ℚ_[p]) (correction ℚ_[p] p) := by
  have he : correction ℚ_[p] p = rescale (-(p:ℚ_[p])) (PowerSeries.exp ℚ_[p]) := by
    ext n
    rw [correction, coeff_mk, coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast,
      mul_one_div]
  rw [he, ← map_pow, exp_pow_eq_rescale_exp, rescale_rescale, rescale_rescale, mul_comm]

lemma correction_at_multiple (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    value (correction ℚ_[p] p) ((p : ℚ_[p])*k) = expNegPSq p ^ k := by
  obtain ⟨B,hB,_⟩ := lift_correction p
  rw [← correction_at_p, ← hB, ← value_pow Padic.norm_p_lt_one, hB, correction_pow]
  unfold value
  apply tsum_congr
  intro n
  rw [coeff_rescale, mul_pow]
  ring

theorem multiple_in_disc {a : ℕ} (ha : p ∣ a) : ‖(a:ℚ_[p])‖ < 1 := by
  exact Padic.norm_natCast_lt_one_iff.mpr ha

/-- Natural inputs divisible by p give a positive integral power of exp(-p²). -/
theorem E_step (a : ℕ) (ha : p ∣ a) :
    E ((a:ℚ_[p])^p) = E (a:ℚ_[p]) ^ p * expNegPSq p ^ (a/p) := by
  rw [E_functional (multiple_in_disc ha), ← correction_at_multiple,
    ← Nat.cast_mul, Nat.mul_div_cancel' ha]

end ArtinHasse
