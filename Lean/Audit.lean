import ArtinHasse

/-! Inspect both the statements and their kernel dependencies. External
results are visible as explicit arguments of the relevant theorems. -/
open ArtinHasse
#check AH_eq_formalExp
#check AH_functional
#check dwork_iff
#check AH_integral
#check AH_transcendental
#check reduced_not_rational
#check reduced_no_recurrence
#check summable_AH_extension_iff
#check E_isometry
#check E_inverse
#check E_functional
#check orbit_at_most_one
#check orbit_powers_at_most_one
#check E_truncation
#check irrational_iff_escapes
#check Certificates.certify
#check Certificates.ep_2

#print CpSchanuel
#print SubspaceInput
#print GoodApproximations
#print Rank.Recurrent
#check E_pow_eq_exp
#check twist_log
#check ell_series
#check ell_error
#check partialL_le
#check index_gap
#check ell_gap
#check ell_not_mem
#check scaled_ell_approximations
#check scaled_ell_exp
#check ell_transcendental
#check consequence_of_algebraic_power
#check irrational_power_of_log_bound
#check Twists.trdeg_cover
#check Twists.eliminate
#check Twists.two_blocks
#check Twists.twist_count
#check root_degree
#check twisted_values
#check embed_exp
#check in_exp_disc
#check restrict_schanuel
#check twisted_values_from_Cp
#check Rank.rank_minor
#check Rank.det_dvd
#check Rank.frob_minor
#check Rank.kernel_cost
#check Rank.hadamard
#check Rank.det_le
#check Rank.arithmetic
#check Rank.minor_bound
#check Rank.block_bound
#check Rank.two_error_rank
#check Rank.rank_48
#check Rank.window_rank
#check Rank.exact_window_bound
#check Rank.recurrence_48

#print axioms ArtinHasse.AH_eq_formalExp
#print axioms ArtinHasse.AH_eq
#print axioms ArtinHasse.unique_solution
#print axioms ArtinHasse.AH_functional
#print axioms ArtinHasse.dwork_iff
#print axioms ArtinHasse.AH_integral
#print axioms ArtinHasse.AH_transcendental
#print axioms ArtinHasse.reduced_not_rational
#print axioms ArtinHasse.reduced_no_recurrence
#print axioms ArtinHasse.unit_coefficients
#print axioms ArtinHasse.summable_AH_extension_iff
#print axioms ArtinHasse.summable_AH_iff
#print axioms ArtinHasse.E_isometry
#print axioms ArtinHasse.E_inverse
#print axioms ArtinHasse.E_functional
#print axioms ArtinHasse.E_ne_zero
#print axioms ArtinHasse.orbit_factor
#print axioms ArtinHasse.orbit_at_most_one
#print axioms ArtinHasse.orbit_powers_at_most_one
#print axioms ArtinHasse.E_truncation
#print axioms ArtinHasse.irrational_iff_escapes
#print axioms ArtinHasse.Certificates.certify
#print axioms ArtinHasse.Certificates.ep_2
#print axioms ArtinHasse.Certificates.square_2
#print axioms ArtinHasse.Certificates.double_2
#print axioms ArtinHasse.Certificates.inverse_2
#print axioms ArtinHasse.Certificates.ep_3
#print axioms ArtinHasse.Certificates.square_3
#print axioms ArtinHasse.Certificates.double_3
#print axioms ArtinHasse.Certificates.inverse_3
#print axioms ArtinHasse.Certificates.ep_5
#print axioms ArtinHasse.Certificates.square_5
#print axioms ArtinHasse.Certificates.double_5
#print axioms ArtinHasse.Certificates.inverse_5
#print axioms ArtinHasse.Certificates.ep_7
#print axioms ArtinHasse.Certificates.square_7
#print axioms ArtinHasse.Certificates.double_7
#print axioms ArtinHasse.Certificates.inverse_7

#print axioms ArtinHasse.E_pow_eq_exp
#print axioms ArtinHasse.twist_log
#print axioms ArtinHasse.ell_series
#print axioms ArtinHasse.ell_error
#print axioms ArtinHasse.partialL_le
#print axioms ArtinHasse.index_gap
#print axioms ArtinHasse.ell_gap
#print axioms ArtinHasse.ell_not_mem
#print axioms ArtinHasse.scaled_ell_approximations
#print axioms ArtinHasse.scaled_ell_exp
#print axioms ArtinHasse.ell_transcendental
#print axioms ArtinHasse.consequence_of_algebraic_power
#print axioms ArtinHasse.irrational_power_of_log_bound
#print axioms ArtinHasse.Twists.trdeg_cover
#print axioms ArtinHasse.Twists.eliminate
#print axioms ArtinHasse.Twists.two_blocks
#print axioms ArtinHasse.Twists.twist_count
#print axioms ArtinHasse.root_degree
#print axioms ArtinHasse.twisted_values
#print axioms ArtinHasse.embed_exp
#print axioms ArtinHasse.in_exp_disc
#print axioms ArtinHasse.restrict_schanuel
#print axioms ArtinHasse.twisted_values_from_Cp
#print axioms ArtinHasse.Rank.rank_minor
#print axioms ArtinHasse.Rank.det_dvd
#print axioms ArtinHasse.Rank.frob_minor
#print axioms ArtinHasse.Rank.kernel_cost
#print axioms ArtinHasse.Rank.hadamard
#print axioms ArtinHasse.Rank.det_le
#print axioms ArtinHasse.Rank.arithmetic
#print axioms ArtinHasse.Rank.minor_bound
#print axioms ArtinHasse.Rank.block_bound
#print axioms ArtinHasse.Rank.two_error_rank
#print axioms ArtinHasse.Rank.rank_48
#print axioms ArtinHasse.Rank.window_rank
#print axioms ArtinHasse.Rank.exact_window_bound
#print axioms ArtinHasse.Rank.recurrence_48

#print Rank.PrefixRec
#check Rank.coeffMatrix_det_ne_zero
#check Rank.prefix_order
#check Rank.prefix_256
#print axioms ArtinHasse.Rank.coeffMatrix_det_ne_zero
#print axioms ArtinHasse.Rank.prefix_order
#print axioms ArtinHasse.Rank.prefix_256

/- Section 11 and Appendix B. The adelic inequality is an argument,
not a proof from the Lean library. -/
#print unitLog
#print AdelicDenominator
#print IntegerLogEstimate
#print Rank.SplitAt
#check log_coeff_le
#check logPart_summable
#check log_exp_small
#check exp_small_nat_mul
#check local_inverse
#check integer_log_estimate
#check power_log_estimate
#check scaled_ell_ne_zero
#check no_rational_power
#check powers_irrational_of_adelic
#check E_irrational_of_adelic
#check rational_zpow_iff
#check Rank.det_rows
#check Rank.rows_le_rank
#check Rank.det_split
#check Rank.product_lower
#check Rank.two_place_obstruction
#check Rank.part_rank
#check Rank.real_labels
#check Rank.padic_labels
#print axioms ArtinHasse.log_coeff_le
#print axioms ArtinHasse.logPart_summable
#print axioms ArtinHasse.log_exp_small
#print axioms ArtinHasse.exp_small_nat_mul
#print axioms ArtinHasse.local_inverse
#print axioms ArtinHasse.integer_log_estimate
#print axioms ArtinHasse.power_log_estimate
#print axioms ArtinHasse.scaled_ell_ne_zero
#print axioms ArtinHasse.no_rational_power
#print axioms ArtinHasse.powers_irrational_of_adelic
#print axioms ArtinHasse.E_irrational_of_adelic
#print axioms ArtinHasse.rational_zpow_iff
#print axioms ArtinHasse.Rank.det_rows
#print axioms ArtinHasse.Rank.rows_le_rank
#print axioms ArtinHasse.Rank.det_split
#print axioms ArtinHasse.Rank.product_lower
#print axioms ArtinHasse.Rank.two_place_obstruction
#print axioms ArtinHasse.Rank.part_rank
#print axioms ArtinHasse.Rank.real_labels
#print axioms ArtinHasse.Rank.padic_labels

/- Appendix B. The input describes the matrix for an arbitrary unbounded
set of integers. Inspect the fields to see the analytic bounds assumed. -/
#print logWeight
#print Rank.ExpansionData
#print InterpolationInput
#check power_log_estimate_ne
#check rational_zpow_of_integer
#check rescale_integer
#check Rank.real_expansion
#check Rank.padic_expansion
#check Rank.expansion_obstruction
#check integer_log_of_interpolation
#check rational_zpow_of_interpolation
#print axioms ArtinHasse.power_log_estimate_ne
#print axioms ArtinHasse.rational_zpow_of_integer
#print axioms ArtinHasse.rescale_integer
#print axioms ArtinHasse.Rank.real_expansion
#print axioms ArtinHasse.Rank.padic_expansion
#print axioms ArtinHasse.Rank.expansion_obstruction
#print axioms ArtinHasse.integer_log_of_interpolation
#print axioms ArtinHasse.rational_zpow_of_interpolation
