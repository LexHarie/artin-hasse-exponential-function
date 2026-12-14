import ArtinHasse.PrimePowers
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

/-- At a positive power of the prime the same degree-independent estimate
applies. The index t below is r - 1. -/
theorem E_prime_power_transcendental {r : ℕ} (hr : 0 < r) :
    Transcendental ℚ (E ((p:ℚ_[p]) ^ r)) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  intro h
  let z := (p:ℚ_[p]) * PrimePowers.logarithm p t
  have hz : ‖z‖ ≤ ‖(p:ℚ_[p])‖^2 := by
    unfold z
    rw [norm_mul, sq]
    exact mul_le_mul_of_nonneg_left (PrimePowers.log_bound t) (norm_nonneg _)
  have he : IsAlgebraic ℚ (pExp z) := by
    have hs := h.pow p
    rw [PrimePowers.exp_identity (PrimePowers.inBall (p:=p) t)] at hs
    exact hs
  obtain ⟨N,hN⟩ := algebraic_exponential_estimate p z hz he
  obtain ⟨A,hA,hlt⟩ := PrimePowers.approximations (p:=p) t 0 N
  rw [pow_zero] at hlt
  have h1 : (1:ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
  exact hlt.not_ge ((hN A hA).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h1 (Fact.out : p.Prime).two_le) (norm_nonneg _)))

/-- Every nonzero integer power of the value at p^r, for every r ≥ 1. -/
theorem E_prime_power_zpow_transcendental {r : ℕ} (hr : 0 < r)
    {k : ℤ} (hk : k ≠ 0) : Transcendental ℚ (E ((p:ℚ_[p]) ^ r) ^ k) := by
  intro ha
  apply E_prime_power_transcendental p hr
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast] at ha
    exact IsAlgebraic.of_pow (Nat.pos_of_ne_zero (show n ≠ 0 by simpa using hk)) ha
  | negSucc n =>
    rw [zpow_negSucc] at ha
    have hi := ha.inv
    rw [inv_inv] at hi
    exact IsAlgebraic.of_pow (Nat.succ_pos n) hi

theorem algebraic_prime_power_iff {r : ℕ} (hr : 0 < r) (k : ℤ) :
    IsAlgebraic ℚ (E ((p:ℚ_[p]) ^ r) ^ k) ↔ k = 0 := by
  constructor
  · exact fun ha => by_contra fun hk => E_prime_power_zpow_transcendental p hr hk ha
  · rintro rfl
    rw [zpow_zero]
    exact isAlgebraic_one

/-- Theorem 8.3 by the rational determinant bound alone. -/
theorem rational_prime_power_iff {r : ℕ} (hr : 0 < r) (k : ℤ) :
    (∃ q : ℚ, (q:ℚ_[p]) = E ((p:ℚ_[p]) ^ r) ^ k) ↔ k = 0 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let y := E ((p:ℚ_[p]) ^ (t+1))
  let z := (p:ℚ_[p]) * PrimePowers.logarithm p t
  have hz : ‖z‖ ≤ ‖(p:ℚ_[p])‖^2 := by
    unfold z
    rw [norm_mul, sq]
    exact mul_le_mul_of_nonneg_left (PrimePowers.log_bound t) (norm_nonneg _)
  have approx : GoodApproximations z := PrimePowers.approximations t
  have hne : z ≠ 0 := by
    intro h
    obtain ⟨A,hA,hlt⟩ := approx 0 0
    rw [h,zero_sub,norm_neg,pow_zero] at hlt
    have hprod := Rank.product_lower p (n:=(A:ℤ)) (by omega)
    rw [Real.norm_eq_abs,Int.cast_natCast,Int.cast_natCast,abs_of_nonneg (by positivity),
      mul_comm] at hprod
    have h1 : (1:ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
    exact hlt.not_ge (hprod.trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ h1 (Fact.out : p.Prime).ne_zero) (norm_nonneg _)))
  have exclude (n : ℕ) (hn : 0 < n) (q : ℚ) (hq : (q:ℚ_[p]) = y ^ n) : False := by
    have he : ((q^p:ℚ) : ℚ_[p]) = pExp z ^ n := by
      have scale : y ^ p = pExp z := PrimePowers.exp_identity (PrimePowers.inBall t)
      rw [Rat.cast_pow,hq,pow_right_comm,scale]
    obtain ⟨N,hN⟩ := power_relative AHProof.minor_supply hz hne hn he
    have hδ : 0 < ((2*n:ℕ):ℝ)⁻¹ ^ 2 := by positivity
    obtain ⟨C,hC⟩ := exists_pow_lt_of_lt_one hδ (Padic.norm_p_lt_one (p:=p))
    obtain ⟨A,hA,hlt⟩ := approx C N
    exact (hN A hA).not_gt (hlt.trans hC)
  constructor
  · rintro ⟨q,hq⟩
    cases k with
    | ofNat n =>
      by_cases hn : n = 0
      · simp [hn]
      exact (exclude n (Nat.pos_of_ne_zero hn) q (by simpa [y] using hq)).elim
    | negSucc n =>
      exfalso
      apply exclude (n+1) (Nat.succ_pos n) q⁻¹
      rw [Rat.cast_inv,hq,zpow_negSucc,inv_inv]
  · rintro rfl
    exact ⟨1,by simp⟩

end ArtinHasse
