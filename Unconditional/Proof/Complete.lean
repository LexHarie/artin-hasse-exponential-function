import Proof.Exclude
import Proof.Algebraic
import Proof

namespace AHProof
open ArtinHasse
variable {p : ℕ} [Fact p.Prime]

theorem descent (z : ℚ_[p]) (e : ℕ) (t : ℝ) (he : 0 < e) (ht : 0 < t)
    (ht' : t < 2) (h : ¬ TooGood ((e:ℚ_[p])*z) t) :
    ∃ N : ℕ, ∀ A : ℕ, N < A → 1 ≤ ‖z - A‖ * (A:ℝ)^2 := by
  by_contra! hneg
  apply h
  intro X
  let L := max X (t*(Real.log e+1)/(2-t))
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp L)
  obtain ⟨A,hA,ha⟩ := hneg (N+1)
  have h2 : 2 ≤ A := by omega
  have heA := Nat.le_mul_of_pos_left A he
  have ha' : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hlog : L < Real.log A :=
    (Real.lt_log_iff_exp_lt ha').mpr (hN.trans (by exact_mod_cast (show N < A by omega)))
  have hm := Real.log_le_log ha' (show (A:ℝ) ≤ (↑(e*A):ℝ) by exact_mod_cast heA)
  refine ⟨e*A,h2.trans heA,((le_max_left _ _).trans_lt hlog).trans_le hm,?_⟩
  rw [norm_sub_rev,Nat.cast_mul,← mul_sub]
  apply (nat_mul_small e (z-(A:ℚ_[p]))).trans
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (A:ℝ)^2 by positivity)
  apply ha.le.trans
  rw [← Real.exp_log (by positivity : (0:ℝ) < (A:ℝ)^2),← Real.exp_add,
    Real.one_le_exp_iff, Real.log_pow]
  have hh := Nat.ceil_lt_add_one (Real.log_nonneg (show (1:ℝ) ≤ (↑(e*A):ℝ)
    by exact_mod_cast (show 1 ≤ e*A by omega)))
  rw [Nat.cast_mul,Real.log_mul (by positivity) ha'.ne'] at hh
  have hk := (div_lt_iff₀ (by linarith : 0 < 2-t)).mp ((le_max_right _ _).trans_lt hlog)
  push_cast
  rw [Real.log_mul (by positivity) ha'.ne']
  linarith only [hk,mul_lt_mul_of_pos_left hh ht]
end AHProof

namespace ArtinHasse
open AHProof
variable (p : ℕ) [Fact p.Prime]

/-- The integer estimate on the entire p²-ball, for algebraic exponential. -/
theorem algebraic_exponential_estimate : AlgebraicIntegerEstimate p := by
  intro z hz ha
  by_cases h : z = 0
  · subst z
    refine ⟨0,fun A hA => ?_⟩
    rw [zero_sub,norm_neg]
    have hpA : 0 < (A:ℝ) := by exact_mod_cast hA
    have hprod := Rank.product_lower p (n:=(A:ℤ)) (by omega)
    rw [Real.norm_eq_abs, Int.cast_natCast,Int.cast_natCast,abs_of_pos hpA,mul_comm] at hprod
    apply hprod.trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ A by exact_mod_cast hA) (show 1 ≤ (2:ℕ) by decide)
  obtain ⟨L,hL,u,hu⟩ := normal_family hz ha
  letI : NumberField L := NumberField.of_module_finite ℚ L
  obtain ⟨e,t,he,ht,ht',hbad⟩ := conjugate_exclusion hz h u hu
  exact descent z e t he ht ht' hbad

/-- Transcendence of the Artin–Hasse value at the prime. -/
theorem E_p_transcendental : Transcendental ℚ (E (p:ℚ_[p])) :=
  transcendental_of_estimate p (algebraic_exponential_estimate p)

/-- Includes both positive and negative exponents. -/
theorem E_p_zpow_transcendental {n : ℤ} (hn : n ≠ 0) :
    Transcendental ℚ (E (p:ℚ_[p]) ^ n) :=
  zpow_transcendental_of_estimate p (algebraic_exponential_estimate p) hn

theorem algebraic_power_iff (n : ℤ) :
    IsAlgebraic ℚ (E (p:ℚ_[p]) ^ n) ↔ n = 0 := by
  constructor
  · exact fun ha => by_contra fun hn => E_p_zpow_transcendental p hn ha
  · rintro rfl
    rw [zpow_zero]
    exact isAlgebraic_one

end ArtinHasse
