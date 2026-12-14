import Proof.Complete

#print ArtinHasse.E
#print ArtinHasse.ell
#print ArtinHasse.pExp
#print ArtinHasse.AlgebraicIntegerEstimate

#check OAI.PiExponent.DistinctMultiplicative.Degree.Weighted.eventual_interpolation_of_separated_weights
#print axioms OAI.PiExponent.DistinctMultiplicative.Degree.Weighted.eventual_interpolation_of_separated_weights
#check RidoutPadic.Analytic.padicAnalytic
#print axioms RidoutPadic.Analytic.padicAnalytic
#check AHProof.det_budget
#print axioms AHProof.det_budget
#check AHProof.real_det
#print axioms AHProof.real_det
#check AHProof.contradiction_integer
#print axioms AHProof.contradiction_integer
#check AHProof.minor_supply
#print axioms AHProof.minor_supply
#check AHProof.integer_estimate
#print axioms AHProof.integer_estimate
#check ArtinHasse.scaled_ell_approximations
#print axioms ArtinHasse.scaled_ell_approximations
#check ArtinHasse.scaled_ell_exp
#print axioms ArtinHasse.scaled_ell_exp
#check ArtinHasse.rational_exponential_estimate
#print axioms ArtinHasse.rational_exponential_estimate
#check ArtinHasse.rational_power_iff
#print axioms ArtinHasse.rational_power_iff
#check ArtinHasse.E_p_irrational
#print axioms ArtinHasse.E_p_irrational
#check AHProof.paired_digits
#print axioms AHProof.paired_digits
#check AHProof.many_words
#print axioms AHProof.many_words
#check AHProof.image_count
#print axioms AHProof.image_count
#check AHProof.packing
#print axioms AHProof.packing
#check AHProof.exponent_gap
#print axioms AHProof.exponent_gap
#check ArtinHasse.transcendental_of_estimate
#print axioms ArtinHasse.transcendental_of_estimate
#check ArtinHasse.zpow_transcendental_of_estimate
#print axioms ArtinHasse.zpow_transcendental_of_estimate
#check AHProof.det_norm_obstruction
#print axioms AHProof.det_norm_obstruction
#check AHProof.lattice_digits
#print axioms AHProof.lattice_digits
#check AHProof.choose_cutoffs
#print axioms AHProof.choose_cutoffs
#check AHProof.lattice_centres
#print axioms AHProof.lattice_centres
#check AHProof.embedded_sum
#print axioms AHProof.embedded_sum
#check AHProof.embedded_bound
#print axioms AHProof.embedded_bound
#check AHProof.ordinary_expansion
#print axioms AHProof.ordinary_expansion
#check AHProof.ordinary_bound
#print axioms AHProof.ordinary_bound

#print ArtinHasse.value
#print ArtinHasse.AH
#print ArtinHasse.logAH
#check ArtinHasse.AH_eq_formalExp
#print axioms ArtinHasse.AH_eq_formalExp
#check ArtinHasse.E_ne_zero
#print axioms ArtinHasse.E_ne_zero
#check AHProof.Grid.minor
#print axioms AHProof.Grid.minor
#check AHProof.atInfinity
#print axioms AHProof.atInfinity
#check AHProof.atPrime
#print axioms AHProof.atPrime
#check AHProof.conflict
#print axioms AHProof.conflict
#check AHProof.exclude
#print axioms AHProof.exclude
#check AHProof.windows
#print axioms AHProof.windows
#check AHProof.directions
#print axioms AHProof.directions
#check AHProof.heightBox
#print axioms AHProof.heightBox
#check AHProof.integral_small
#print axioms AHProof.integral_small
#check AHProof.normal_family
#print axioms AHProof.normal_family
#check AHProof.assemble
#print axioms AHProof.assemble
#check AHProof.multiplicative_exclusion
#print axioms AHProof.multiplicative_exclusion
#check AHProof.conjugate_exclusion
#print axioms AHProof.conjugate_exclusion
#check AHProof.descent
#print axioms AHProof.descent
#check ArtinHasse.algebraic_exponential_estimate
#print axioms ArtinHasse.algebraic_exponential_estimate
#check ArtinHasse.E_p_transcendental
#print axioms ArtinHasse.E_p_transcendental
#check ArtinHasse.E_p_zpow_transcendental
#print axioms ArtinHasse.E_p_zpow_transcendental
#check ArtinHasse.algebraic_power_iff
#print axioms ArtinHasse.algebraic_power_iff

#print ArtinHasse.lacunary
#print ArtinHasse.formalExp
#print ArtinHasse.partialExp

-- Check the conclusion against an explicit power series with coefficients
-- taken from exp(sum_j X^(p^j) / p^j), without referring to E in the goal.
open PowerSeries in
example (p : ℕ) [hp : Fact p.Prime] (k : ℤ) (hk : k ≠ 0) :
    Transcendental ℚ
      ((∑' n : ℕ, (coeff (R := ℚ_[p]) n
        (ArtinHasse.formalExp (ArtinHasse.logAH ℚ_[p] p))) * (p:ℚ_[p])^n) ^ k) := by
  rw [← ArtinHasse.AH_eq_formalExp hp.out.two_le]
  exact ArtinHasse.E_p_zpow_transcendental p hk

-- The exponent r of the input is independent of the integer exponent k.
#check ArtinHasse.PrimePowers.exp_identity
#print axioms ArtinHasse.PrimePowers.exp_identity
#check ArtinHasse.PrimePowers.approximations
#print axioms ArtinHasse.PrimePowers.approximations
#check ArtinHasse.E_prime_power_transcendental
#print axioms ArtinHasse.E_prime_power_transcendental
#check ArtinHasse.E_prime_power_zpow_transcendental
#print axioms ArtinHasse.E_prime_power_zpow_transcendental
#check ArtinHasse.algebraic_prime_power_iff
#print axioms ArtinHasse.algebraic_prime_power_iff
#check ArtinHasse.rational_prime_power_iff
#print axioms ArtinHasse.rational_prime_power_iff

-- Check the stronger result directly against the coefficients of the defining series.
open PowerSeries in
example (p : ℕ) [hp : Fact p.Prime] (r : ℕ) (hr : 0 < r) (k : ℤ) (hk : k ≠ 0) :
    Transcendental ℚ
      ((∑' n : ℕ, (coeff (R := ℚ_[p]) n
        (ArtinHasse.formalExp (ArtinHasse.logAH ℚ_[p] p))) * ((p:ℚ_[p])^r)^n) ^ k) := by
  rw [← ArtinHasse.AH_eq_formalExp hp.out.two_le]
  exact ArtinHasse.E_prime_power_zpow_transcendental p hr hk
