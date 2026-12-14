-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Polynomial.HilbertPoly
import OAI.Cluster.B030
import Mathlib.Data.Fintype.Option
import OAI.Cluster.B006
import OAI.Cluster.B005
import Mathlib.Algebra.Polynomial.Roots
import OAI.Cluster.B007
import OAI.Cluster.B031
import OAI.Cluster.B008
import OAI.Cluster.B009

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.PositiveDimensionalHilbert
section
namespace OAI

namespace PiExponentJets.W64

open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k] [Fintype σ]

theorem regular_sequence_series_general
    (hσ : 0 < Fintype.card σ)
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs) :
    sectionHilbertSeries (Ideal.ofList rs) =
      (∏ i ∈ Finset.range rs.length, (1 - PowerSeries.X ^ degreeAt degrees i)) *
        (PowerSeries.invOneSubPow ℤ (Fintype.card σ)).val := by
  have h := regular_prefix_series rs degrees hhom hreg rs.length le_rfl
  simp only [List.take_length] at h
  rwa [sectionHilbertSeries_bot hσ] at h

theorem degreePolynomial_coe (D : ℕ → ℕ) (m : ℕ) :
    ((degreePolynomial D m) : PowerSeries ℤ) =
      ∏ i ∈ Finset.range m, ∑ j ∈ Finset.range (D i),
        (PowerSeries.X : PowerSeries ℤ) ^ j := by
  change (Polynomial.coeToPowerSeries.ringHom : Polynomial ℤ →+* PowerSeries ℤ)
    (∏ i ∈ Finset.range m, ∑ j ∈ Finset.range (D i),
      (Polynomial.X : Polynomial ℤ) ^ j) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_pow]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

theorem regular_sequence_series_residual
    (hσ : 0 < Fintype.card σ)
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length ≤ Fintype.card σ) :
    sectionHilbertSeries (Ideal.ofList rs) =
      ((degreePolynomial (degreeAt degrees) rs.length) : PowerSeries ℤ) *
        (PowerSeries.invOneSubPow ℤ (Fintype.card σ - rs.length)).val := by
  rw [regular_sequence_series_general hσ rs degrees hhom hreg]
  have hn : Fintype.card σ = rs.length + (Fintype.card σ - rs.length) :=
    (Nat.add_sub_of_le hlen).symm
  have hi := congrArg (PowerSeries.invOneSubPow ℤ) hn
  rw [PowerSeries.invOneSubPow_add] at hi
  rw [hi, Units.val_mul, ← mul_assoc,
    degree_factors_mul_invOneSubPow, ← degreePolynomial_coe]

noncomputable def rationalSectionHilbertSeries (I : Ideal (MvPolynomial σ k)) :
    PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (sectionHilbertSeries I)

omit [Fintype σ] in
@[simp] theorem coeff_rationalSectionHilbertSeries
    (I : Ideal (MvPolynomial σ k)) (n : ℕ) :
    PowerSeries.coeff n (rationalSectionHilbertSeries I) =
      (Module.finrank k (quotientSection I n) : ℚ) := by
  simp [rationalSectionHilbertSeries, PowerSeries.coeff_map]

noncomputable def rationalDegreePolynomial (D : ℕ → ℕ) (m : ℕ) : Polynomial ℚ :=
  (degreePolynomial D m).map (Int.castRingHom ℚ)

theorem rationalDegreePolynomial_eval_one (D : ℕ → ℕ) (m : ℕ) :
    (rationalDegreePolynomial D m).eval 1 =
      (∏ i ∈ Finset.range m, D i : ℕ) := by
  rw [rationalDegreePolynomial, Polynomial.eval_one_map, degreePolynomial_eval_one]
  simp

theorem map_int_invOneSubPow (r : ℕ) :
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.invOneSubPow ℤ r).val =
      (PowerSeries.invOneSubPow ℚ r).val := by
  cases r with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ r =>
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
    ext n
    simp [PowerSeries.coeff_map]

theorem rational_regular_sequence_series_residual
    (hσ : 0 < Fintype.card σ)
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length ≤ Fintype.card σ) :
    rationalSectionHilbertSeries (Ideal.ofList rs) =
      ((rationalDegreePolynomial (degreeAt degrees) rs.length) : PowerSeries ℚ) *
        (PowerSeries.invOneSubPow ℚ (Fintype.card σ - rs.length)).val := by
  rw [rationalSectionHilbertSeries,
    regular_sequence_series_residual hσ rs degrees hhom hreg hlen,
    map_mul, map_int_invOneSubPow]
  rw [← Polynomial.polynomial_map_coe]
  rfl

noncomputable def regularSequenceHilbertPolynomial
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ) : Polynomial ℚ :=
  Polynomial.hilbertPoly (rationalDegreePolynomial (degreeAt degrees) rs.length)
    (Fintype.card σ - rs.length)

theorem regularSequenceHilbertPolynomial_eventually_exact
    (hσ : 0 < Fintype.card σ)
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length ≤ Fintype.card σ) (n : ℕ)
    (hn : (rationalDegreePolynomial (degreeAt degrees) rs.length).natDegree < n) :
    (Module.finrank k (quotientSection (Ideal.ofList rs) n) : ℚ) =
      (regularSequenceHilbertPolynomial rs degrees).eval (n : ℚ) := by
  rw [← coeff_rationalSectionHilbertSeries,
    rational_regular_sequence_series_residual hσ rs degrees hhom hreg hlen]
  exact Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval _ hn

theorem hilbertPolynomial_top_coefficient (p : Polynomial ℚ) (r : ℕ) (hr : 0 < r) :
    (Polynomial.hilbertPoly p r).coeff (r-1) =
      p.eval 1 * ((r-1).factorial : ℚ)⁻¹ := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  simp only [Nat.succ_sub_one, Polynomial.hilbertPoly_succ,
    Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul,
    Polynomial.coeff_preHilbertPoly_self]
  rw [← Finset.sum_mul]
  congr 1
  simp [Polynomial.eval_eq_sum, Polynomial.sum]

theorem hilbertPolynomial_natDegree_le (p : Polynomial ℚ) (r : ℕ) (hr : 0 < r) :
    (Polynomial.hilbertPoly p r).natDegree ≤ r-1 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  simp only [Nat.succ_sub_one, Polynomial.hilbertPoly_succ]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_smul_le _ _).trans
    (Polynomial.natDegree_preHilbertPoly ℚ s i).le

theorem hilbertPolynomial_degree_and_leading
    (p : Polynomial ℚ) (r : ℕ) (hr : 0 < r) (hp : p.eval 1 ≠ 0) :
    (Polynomial.hilbertPoly p r).natDegree = r-1 ∧
      (Polynomial.hilbertPoly p r).leadingCoeff = p.eval 1 * ((r-1).factorial : ℚ)⁻¹ := by
  have hf : (((r-1).factorial : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (r-1)
  have hc : (Polynomial.hilbertPoly p r).coeff (r-1) ≠ 0 := by
    rw [hilbertPolynomial_top_coefficient p r hr]
    exact mul_ne_zero hp (inv_ne_zero hf)
  have hd := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (hilbertPolynomial_natDegree_le p r hr) hc
  refine ⟨hd, ?_⟩
  rw [Polynomial.leadingCoeff, hd, hilbertPolynomial_top_coefficient p r hr]

noncomputable def hilbertMultiplicity (p : Polynomial ℚ) (ringDimension : ℕ) : ℚ :=
  p.coeff (ringDimension-1) * ((ringDimension-1).factorial : ℚ)

theorem regularSequenceHilbertPolynomial_multiplicity
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hlen : rs.length < Fintype.card σ) :
    hilbertMultiplicity (regularSequenceHilbertPolynomial rs degrees)
        (Fintype.card σ - rs.length) =
      (∏ i ∈ Finset.range rs.length, degreeAt degrees i : ℕ) := by
  have hr : 0 < Fintype.card σ - rs.length := Nat.sub_pos_of_lt hlen
  have hf : (((Fintype.card σ - rs.length - 1).factorial : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (Fintype.card σ - rs.length - 1)
  rw [hilbertMultiplicity, regularSequenceHilbertPolynomial,
    hilbertPolynomial_top_coefficient _ _ hr, mul_assoc, inv_mul_cancel₀ hf,
    mul_one, rationalDegreePolynomial_eval_one]

theorem regular_sequence_has_hilbert_polynomial_with_degree_product
    (hσ : 0 < Fintype.card σ)
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length < Fintype.card σ) :
    ∃ p : Polynomial ℚ,
      (∃ N : ℕ, ∀ n : ℕ, N < n →
        (Module.finrank k (quotientSection (Ideal.ofList rs) n) : ℚ) = p.eval (n : ℚ)) ∧
      hilbertMultiplicity p (Fintype.card σ - rs.length) =
        (∏ i ∈ Finset.range rs.length, degreeAt degrees i : ℕ) := by
  refine ⟨regularSequenceHilbertPolynomial rs degrees, ?_,
    regularSequenceHilbertPolynomial_multiplicity rs degrees hlen⟩
  refine ⟨(rationalDegreePolynomial (degreeAt degrees) rs.length).natDegree, ?_⟩
  intro n hn
  exact regularSequenceHilbertPolynomial_eventually_exact hσ rs degrees hhom hreg hlen.le n hn

end PiExponentJets.W64

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.HomogeneousHilbertExistence
section
namespace OAI

namespace PiExponentJets.W64

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type v} [Field k]

theorem iteratedColon_eq_colon_power {σ : Type u} [Finite σ]
    (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k) (n : ℕ) :
    iteratedColon I f n = I.colon {f^n} := by
  induction n with
  | zero => simp only [iteratedColon_zero, PiExponentJets.W06.colon_pow_zero]
  | succ n ih => rw [iteratedColon_succ, ih, PiExponentJets.W06.colon_pow_succ]

theorem sectionHilbertSeries_rename {σ τ : Type u} [Finite σ] [Finite τ]
    (e : σ ≃ τ) (I : Ideal (MvPolynomial σ k)) :
    sectionHilbertSeries I =
      sectionHilbertSeries (I.map (MvPolynomial.rename e).toRingHom) := by
  ext n
  simp only [coeff_sectionHilbertSeries,
    PiExponentSiegel.W08.renameQuotientSection_finrank e I n]

theorem sectionHilbertSeries_coordinate {σ : Type u} [Finite σ]
    (I : Ideal (MvPolynomial (Option σ) k)) (hX : MvPolynomial.X none ∈ I) :
    sectionHilbertSeries I =
      sectionHilbertSeries (PiExponentSiegel.W08.coordinateImageIdeal I) := by
  ext n
  simp only [coeff_sectionHilbertSeries,
    PiExponentSiegel.W08.coordinateQuotientSection_finrank I hX n]

theorem exists_homogeneous_hilbert_numerator
    (σ : Type u) [Fintype σ] (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    ∃ P : Polynomial ℤ, sectionHilbertSeries I =
      (P : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ (Fintype.card σ)).val := by
  classical
  refine Fintype.induction_empty_option
    (P := fun τ _ => ∀ J : Ideal (MvPolynomial τ k),
      J.IsHomogeneous (MvPolynomial.homogeneousSubmodule τ k) →
      ∃ P : Polynomial ℤ, sectionHilbertSeries J =
        (P : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ (Fintype.card τ)).val)
    ?_ ?_ ?_ σ I hI
  · intro α β _ e ih J hJ
    let : Fintype α := Fintype.ofEquiv β e.symm
    obtain ⟨P, hP⟩ := ih (J.map (MvPolynomial.rename e.symm).toRingHom)
      (PiExponentSiegel.W08.renameImageIdeal_homogeneous e.symm J hJ)
    refine ⟨P, ?_⟩
    rw [sectionHilbertSeries_rename e.symm J]
    simpa only [Fintype.card_congr e] using hP
  · intro J _
    exact exists_hilbert_numerator_no_variables (by simp) J
  · intro α _ ih J hJ
    let f : MvPolynomial (Option α) k := MvPolynomial.X none
    have hf : f.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X k none
    obtain ⟨m, hm⟩ := PiExponentJets.W06.exists_colon_pow_stable J f
    have hstable : iteratedColon J f (m+1) = iteratedColon J f m := by
      simpa only [iteratedColon_eq_colon_power] using hm
    let Jlower : ℕ → Ideal (MvPolynomial (Option α) k) :=
      fun j => Ideal.span {f} ⊔ iteratedColon J f j
    have hlower : ∀ j, (Jlower j).IsHomogeneous
        (MvPolynomial.homogeneousSubmodule (Option α) k) := by
      intro j
      apply Ideal.IsHomogeneous.sup
      · apply Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule (Option α) k)
        intro g hg
        obtain rfl := Set.mem_singleton_iff.mp hg
        exact ⟨1, hf⟩
      · exact iteratedColon_homogeneous J hJ f hf j
    have hX : ∀ j, MvPolynomial.X none ∈ Jlower j := by
      intro j
      have hinc : Ideal.span {f} ≤ Jlower j := le_sup_left
      exact hinc (Ideal.subset_span (Set.mem_singleton f))
    choose P hP using fun j => ih (PiExponentSiegel.W08.coordinateImageIdeal (Jlower j))
      (PiExponentSiegel.W08.coordinateImageIdeal_homogeneous (Jlower j) (hlower j))
    have hseries : ∀ j, sectionHilbertSeries (Ideal.span {f} ⊔ iteratedColon J f j) =
        (P j : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ (Fintype.card α)).val := by
      intro j
      rw [show Ideal.span {f} ⊔ iteratedColon J f j = Jlower j from rfl,
        sectionHilbertSeries_coordinate (Jlower j) (hX j)]
      exact hP j
    refine ⟨colonHilbertNumerator P m, ?_⟩
    simpa only [Fintype.card_option] using
      stabilized_colon_polynomial_numerator J hJ f hf m (Fintype.card α) hstable P hseries

end PiExponentJets.W64

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.HomogeneousHilbertPolynomial
section
namespace OAI

namespace PiExponentJets.W64

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type v} [Field k]

theorem rational_hilbert_numerator {σ : Type u} [Fintype σ]
    (I : Ideal (MvPolynomial σ k)) (P : Polynomial ℤ)
    (hP : sectionHilbertSeries I =
      (P : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ (Fintype.card σ)).val) :
    rationalSectionHilbertSeries I =
      ((P.map (Int.castRingHom ℚ)) : PowerSeries ℚ) *
        (PowerSeries.invOneSubPow ℚ (Fintype.card σ)).val := by
  rw [rationalSectionHilbertSeries, hP, map_mul, map_int_invOneSubPow,
    ← Polynomial.polynomial_map_coe]

theorem exists_homogeneous_hilbert_polynomial
    (σ : Type u) [Fintype σ] (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    ∃ p : Polynomial ℚ, ∃ N : ℕ, ∀ n : ℕ, N < n →
      (Module.finrank k (quotientSection I n) : ℚ) = p.eval (n : ℚ) := by
  obtain ⟨P, hP⟩ := exists_homogeneous_hilbert_numerator σ I hI
  refine ⟨Polynomial.hilbertPoly (P.map (Int.castRingHom ℚ)) (Fintype.card σ),
    (P.map (Int.castRingHom ℚ)).natDegree, ?_⟩
  intro n hn
  rw [← coeff_rationalSectionHilbertSeries, rational_hilbert_numerator I P hP]
  exact Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval _ hn

theorem exists_homogeneous_hilbert_polynomial_degree_le
    (σ : Type u) [Fintype σ] (hσ : 0 < Fintype.card σ)
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    ∃ p : Polynomial ℚ,
      (∃ N : ℕ, ∀ n : ℕ, N < n →
        (Module.finrank k (quotientSection I n) : ℚ) = p.eval (n : ℚ)) ∧
      p.natDegree ≤ Fintype.card σ - 1 := by
  obtain ⟨P, hP⟩ := exists_homogeneous_hilbert_numerator σ I hI
  refine ⟨Polynomial.hilbertPoly (P.map (Int.castRingHom ℚ)) (Fintype.card σ),
    ⟨(P.map (Int.castRingHom ℚ)).natDegree, ?_⟩,
    hilbertPolynomial_natDegree_le _ _ hσ⟩
  intro n hn
  rw [← coeff_rationalSectionHilbertSeries, rational_hilbert_numerator I P hP]
  exact Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval _ hn

end PiExponentJets.W64

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeDegreeExistence
section
namespace OAI

namespace PiExponentJets.W27
open PiExponentJets.W64
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k] [Fintype σ]

theorem exists_prime_hilbert_polynomial_degree_ge_one
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (i : σ) (hi : MvPolynomial.X i ∉ P) :
    ∃ p : Polynomial ℚ, ∃ N : ℕ,
      (∀ n : ℕ, N < n →
        (Module.finrank k (quotientSection P n) : ℚ) = p.eval (n : ℚ)) ∧
      1 ≤ p.leadingCoeff * (p.natDegree.factorial : ℚ) := by
  obtain ⟨p, N, hp⟩ := exists_homogeneous_hilbert_polynomial σ P hP
  refine ⟨p, N, hp, ?_⟩
  apply prime_eventual_hilbert_degree_ge_one P i hi p (N+1)
  intro n hn
  exact (hp n (by omega)).symm

omit [Fintype σ] in
theorem quotient_eventual_hilbert_coefficient_nonneg
    (I : Ideal (MvPolynomial σ k)) (p : Polynomial ℚ) (N d : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) =
      (Module.finrank k (quotientSection I n) : ℚ))
    (hd : p.natDegree ≤ d) : 0 ≤ p.coeff d * (d.factorial : ℚ) := by
  have hl : 0 ≤ p.leadingCoeff :=
    polynomial_leadingCoeff_nonneg_of_eventually_nonneg p N (by
      intro n hn
      rw [hp n hn]
      positivity)
  rcases eq_or_lt_of_le hd with heq | hlt
  · rw [← heq, ← Polynomial.leadingCoeff]
    exact mul_nonneg hl (by positivity)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]

end PiExponentJets.W27

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.ColonHilbertPolynomial
section
namespace OAI

namespace PiExponentJets.W64

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Finite σ]

noncomputable def shiftHilbertPolynomial (p : Polynomial ℚ) (d : ℕ) : Polynomial ℚ :=
  p.comp (Polynomial.X - Polynomial.C (d : ℚ))

@[simp] theorem shiftHilbertPolynomial_eval (p : Polynomial ℚ) (d n : ℕ)
    (hdn : d ≤ n) :
    (shiftHilbertPolynomial p d).eval (n : ℚ) = p.eval ((n-d : ℕ) : ℚ) := by
  simp [shiftHilbertPolynomial, Polynomial.eval_comp, Nat.cast_sub hdn]

@[simp] theorem shiftHilbertPolynomial_natDegree (p : Polynomial ℚ) (d : ℕ) :
    (shiftHilbertPolynomial p d).natDegree = p.natDegree := by
  rw [shiftHilbertPolynomial, Polynomial.natDegree_comp,
    Polynomial.natDegree_X_sub_C, mul_one]

@[simp] theorem shiftHilbertPolynomial_leadingCoeff (p : Polynomial ℚ) (d : ℕ) :
    (shiftHilbertPolynomial p d).leadingCoeff = p.leadingCoeff := by
  rw [shiftHilbertPolynomial, Polynomial.leadingCoeff_comp]
  · rw [Polynomial.leadingCoeff_X_sub_C, one_pow, mul_one]
  · rw [Polynomial.natDegree_X_sub_C]
    exact one_ne_zero

theorem shiftHilbertPolynomial_top_coeff (p : Polynomial ℚ) (d t : ℕ)
    (hp : p.natDegree ≤ t) :
    (shiftHilbertPolynomial p d).coeff t = p.coeff t := by
  by_cases he : p.natDegree = t
  · rw [← he]
    calc
      (shiftHilbertPolynomial p d).coeff p.natDegree =
          (shiftHilbertPolynomial p d).coeff (shiftHilbertPolynomial p d).natDegree := by
            rw [shiftHilbertPolynomial_natDegree]
      _ = (shiftHilbertPolynomial p d).leadingCoeff := Polynomial.coeff_natDegree
      _ = p.leadingCoeff := shiftHilbertPolynomial_leadingCoeff p d
      _ = p.coeff p.natDegree := Polynomial.coeff_natDegree.symm
  · have ht : p.natDegree < t := lt_of_le_of_ne hp he
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (by simpa using ht : (shiftHilbertPolynomial p d).natDegree < t),
      Polynomial.coeff_eq_zero_of_natDegree_lt ht]

theorem hilbertMultiplicity_shift (p : Polynomial ℚ) (d r : ℕ)
    (hp : p.natDegree ≤ r-1) :
    hilbertMultiplicity (shiftHilbertPolynomial p d) r = hilbertMultiplicity p r := by
  unfold hilbertMultiplicity
  rw [shiftHilbertPolynomial_top_coeff p d (r-1) hp]

theorem hilbertMultiplicity_add (p q : Polynomial ℚ) (r : ℕ) :
    hilbertMultiplicity (p+q) r = hilbertMultiplicity p r + hilbertMultiplicity q r := by
  simp [hilbertMultiplicity, add_mul]

theorem colon_hilbert_polynomial_eventually
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (pJ pP : Polynomial ℚ) (NJ NP : ℕ)
    (hJ : ∀ n : ℕ, NJ < n →
      (Module.finrank k (quotientSection (Ideal.span {f} ⊔ I) n) : ℚ) = pJ.eval (n : ℚ))
    (hP : ∀ n : ℕ, NP < n →
      (Module.finrank k (quotientSection (I.colon {f}) n) : ℚ) = pP.eval (n : ℚ)) :
    ∀ n : ℕ, NJ + NP + d < n →
      (Module.finrank k (quotientSection I n) : ℚ) =
        (pJ + shiftHilbertPolynomial pP d).eval (n : ℚ) := by
  intro n hn
  have hdn : d ≤ n := by omega
  have hnJ : NJ < n := by omega
  have hnP : NP < n-d := by omega
  have h := colon_hilbert_step I hI f hf (n-d)
  rw [Nat.sub_add_cancel hdn] at h
  have hc : (Module.finrank k (quotientSection I n) : ℚ) =
      (Module.finrank k (quotientSection (Ideal.span {f} ⊔ I) n) : ℚ) +
      (Module.finrank k (quotientSection (I.colon {f}) (n-d)) : ℚ) := by
    exact_mod_cast h.symm
  rw [hc, hJ n hnJ, hP (n-d) hnP,
    Polynomial.eval_add, shiftHilbertPolynomial_eval pP d n hdn]

theorem colon_hilbert_polynomial_multiplicity
    (pJ pP : Polynomial ℚ) (d r : ℕ) (hP : pP.natDegree ≤ r-1) :
    hilbertMultiplicity (pJ + shiftHilbertPolynomial pP d) r =
      hilbertMultiplicity pJ r + hilbertMultiplicity pP r := by
  rw [hilbertMultiplicity_add, hilbertMultiplicity_shift pP d r hP]

end PiExponentJets.W64

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.HilbertPolynomial
section
namespace OAI

namespace PiExponentJets.W22

open PiExponentJets.W64
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k] [Fintype σ]

theorem polynomial_eq_of_nat_tail (p q : Polynomial ℚ) (N : ℕ)
    (h : ∀ n : ℕ, N < n → p.eval (n : ℚ) = q.eval (n : ℚ)) : p = q := by
  have hinj : Function.Injective (fun n : ℕ => ((N + 1 + n : ℕ) : ℚ)) := by
    intro a b hab
    change ((N + 1 + a : ℕ) : ℚ) = ((N + 1 + b : ℕ) : ℚ) at hab
    have hab' : N + 1 + a = N + 1 + b := by exact_mod_cast hab
    omega
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hinj).mono
  rintro x ⟨n, rfl⟩
  exact h _ (by omega)

noncomputable def actualHP (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) : Polynomial ℚ :=
  (exists_homogeneous_hilbert_polynomial σ I hI).choose

theorem actualHP_eventually (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      (Module.finrank k (quotientSection I n) : ℚ) = (actualHP I hI).eval (n : ℚ) :=
  (exists_homogeneous_hilbert_polynomial σ I hI).choose_spec

theorem actualHP_unique (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (p : Polynomial ℚ) (N : ℕ)
    (hp : ∀ n : ℕ, N < n →
      (Module.finrank k (quotientSection I n) : ℚ) = p.eval (n : ℚ)) :
    actualHP I hI = p := by
  obtain ⟨M, hM⟩ := actualHP_eventually I hI
  apply polynomial_eq_of_nat_tail _ _ (M + N)
  intro n hn
  exact (hM n (by omega)).symm.trans (hp n (by omega))

theorem actualHP_congr {I J : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (h : I = J) :
    actualHP I hI = actualHP J hJ := by
  subst J
  rfl

theorem actualHP_top
    (h : (⊤ : Ideal (MvPolynomial σ k)).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k)) : actualHP ⊤ h = 0 := by
  apply actualHP_unique _ h 0 0
  intro n _
  have hz : Module.finrank k (quotientSection (⊤ : Ideal (MvPolynomial σ k)) n) = 0 :=
    Module.finrank_eq_zero_of_subsingleton k _
  simp only [hz, Nat.cast_zero, Polynomial.eval_zero]

theorem actualHP_leadingCoeff_nonneg (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    0 ≤ (actualHP I hI).leadingCoeff := by
  obtain ⟨N, hN⟩ := actualHP_eventually I hI
  apply W27.polynomial_leadingCoeff_nonneg_of_eventually_nonneg _ (N + 1)
  intro n hn
  rw [← hN n (by omega)]
  positivity

theorem actualHP_natDegree_antitone {I J : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (hIJ : I ≤ J) :
    (actualHP J hJ).natDegree ≤ (actualHP I hI).natDegree := by
  by_cases hz : actualHP J hJ = 0
  · simp only [hz, Polynomial.natDegree_zero, Nat.zero_le]
  have hpos : 0 < (actualHP J hJ).leadingCoeff :=
    lt_of_le_of_ne (actualHP_leadingCoeff_nonneg J hJ)
      (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hz))
  obtain ⟨NI, hNI⟩ := actualHP_eventually I hI
  obtain ⟨NJ, hNJ⟩ := actualHP_eventually J hJ
  apply W24.natDegree_le_of_eventual_polynomial_le _ _ hpos (NI + NJ + 1)
  intro n hn
  rw [← hNI n (by omega), ← hNJ n (by omega)]
  have hdim := (quotientSectionFactor I J hIJ n).finrank_range_le
  rw [LinearMap.range_eq_top.mpr (quotientSectionFactor_surjective I J hIJ n),
    finrank_top] at hdim
  exact_mod_cast hdim

theorem actualHP_colon_step (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hJ : (Ideal.span {f} ⊔ I).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hP : (I.colon {f}).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    actualHP I hI = actualHP (Ideal.span {f} ⊔ I) hJ +
      shiftHilbertPolynomial (actualHP (I.colon {f}) hP) d := by
  obtain ⟨NJ, hNJ⟩ := actualHP_eventually (Ideal.span {f} ⊔ I) hJ
  obtain ⟨NP, hNP⟩ := actualHP_eventually (I.colon {f}) hP
  apply actualHP_unique I hI _ (NJ + NP + d)
  exact colon_hilbert_polynomial_eventually I hI f hf _ _ NJ NP hNJ hNP

end PiExponentJets.W22

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeHilbertComparison
section
namespace OAI

namespace PiExponentJets.W24

open MvPolynomial Polynomial Finset
open PiExponentJets.W64

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k] [Fintype σ]

theorem normalization_binomial_lower_bound (s : ℕ)
    (I : Ideal (MvPolynomial σ k))
    (g : MvPolynomial (Fin s) k →ₐ[k] (MvPolynomial σ k ⧸ I))
    (hg : Function.Injective g) (F : Fin s → MvPolynomial σ k)
    (hF : ∀ i, Ideal.Quotient.mk I (F i) = g (MvPolynomial.X i))
    (D : ℕ) (hD : ∀ i, (F i).totalDegree ≤ D) (m : ℕ) :
    (m + s).choose s ≤ Module.finrank k (quotientDegreeFiltration I (D * m)) := by
  let L : restrictTotalDegree (Fin s) k m →ₗ[k]
      quotientDegreeFiltration I (D * m) :=
    { toFun := fun p => ⟨g p, by
        simpa only [Nat.mul_comm D m] using
          normalization_mem_quotientDegreeFiltration I g F hF D hD m p
            ((mem_restrictTotalDegree _ _ _).mp p.property)⟩
      map_add' := fun p q => Subtype.ext (g.map_add p q)
      map_smul' := fun c p => Subtype.ext (g.toLinearMap.map_smul c p) }
  rw [← W32.finrank_restrictTotalDegree k s m]
  exact LinearMap.finrank_le_finrank_of_injective (f := L)
    (fun p q h => Subtype.ext (hg (congrArg Subtype.val h)))

theorem normalization_binomial_lower_growth (s : ℕ)
    (I : Ideal (MvPolynomial σ k))
    (g : MvPolynomial (Fin s) k →ₐ[k] (MvPolynomial σ k ⧸ I))
    (hg : Function.Injective g) :
    ∃ D : ℕ, 0 < D ∧ ∀ m : ℕ,
      (m + s).choose s ≤ Module.finrank k (quotientDegreeFiltration I (D * m)) := by
  classical
  choose F hF using fun i : Fin s => Ideal.Quotient.mk_surjective (g (MvPolynomial.X i))
  let D := max (Finset.univ.sup fun i => (F i).totalDegree) 1
  have hD : ∀ i, (F i).totalDegree ≤ D := fun i =>
    (Finset.le_sup (f := fun j : Fin s => (F j).totalDegree)
      (Finset.mem_univ i)).trans (le_max_left _ _)
  exact ⟨D, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),
    normalization_binomial_lower_bound s I g hg F hF D hD⟩

theorem prime_quotientDegreeFiltration_finrank_pos
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule σ k))
    (i : σ) (hi : MvPolynomial.X i ∉ P) (n : ℕ) :
    0 < Module.finrank k (quotientDegreeFiltration P n) := by
  rw [W25.quotientDegreeFiltration_finrank_eq_sum P hP n]
  exact (W27.prime_quotientSection_finrank_pos P i hi 0).trans_le
    (Finset.single_le_sum (s := Finset.range (n + 1)) (a := 0)
      (f := fun j => Module.finrank k (quotientSection P j))
      (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ n)))

theorem prime_hilbert_natDegree_add_one_eq_krullDim
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule σ k))
    (i : σ) (hi : MvPolynomial.X i ∉ P)
    (p : Polynomial ℚ) (N : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) =
      (Module.finrank k (quotientSection P n) : ℚ)) :
    (p.natDegree + 1 : WithBot ℕ∞) = ringKrullDim (MvPolynomial σ k ⧸ P) := by
  have hpl : 0 < p.leadingCoeff :=
    W27.polynomial_leadingCoeff_pos_of_eventually_pos p N (by
      intro n hn
      rw [hp n hn]
      exact_mod_cast W27.prime_quotientSection_finrank_pos P i hi n)
  have hp0 : p ≠ 0 := leadingCoeff_ne_zero.mp (ne_of_gt hpl)
  obtain ⟨q, hqd, hq⟩ := exists_eventual_cumulative_polynomial
    (fun n => Module.finrank k (quotientSection P n)) p hp0 N hp
  have hqv (n : ℕ) (hn : N ≤ n) :
      q.eval (n : ℚ) = (Module.finrank k (quotientDegreeFiltration P n) : ℚ) := by
    rw [hq n hn, W25.quotientDegreeFiltration_finrank_eq_sum P hP n]
  have hql : 0 < q.leadingCoeff :=
    W27.polynomial_leadingCoeff_pos_of_eventually_pos q N (by
      intro n hn
      rw [hqv n hn]
      exact_mod_cast prime_quotientDegreeFiltration_finrank_pos P hP i hi n)
  obtain ⟨s, g, hg, hfin, hdim⟩ :=
    exists_finite_normalization_with_dimension k (MvPolynomial σ k ⧸ P)
  obtain ⟨D, hD, hlo⟩ := normalization_binomial_lower_growth s P g hg
  obtain ⟨C, E, hC, hup⟩ := W29.finite_normalization_upper_growth P g hfin
  have hdeg : q.natDegree = s := natDegree_eq_of_polynomial_growth_bounds
      q (W32.polynomialGrowth s) (W32.scaledPolynomialGrowth C s) s
      hql (W32.polynomialGrowth_leadingCoeff_pos s)
      (W32.polynomialGrowth_natDegree s) (W32.scaledPolynomialGrowth_natDegree_le C s)
      (D : ℚ) 0 (C : ℚ) (E : ℚ) N (by
        intro n hn
        have hDn : N ≤ D * n := hn.trans (by nlinarith)
        rw [add_zero, ← Nat.cast_mul, hqv (D * n) hDn, W32.polynomialGrowth_eval]
        exact_mod_cast hlo n) (by
        intro n hn
        rw [hqv n hn, ← Nat.cast_mul, ← Nat.cast_add,
          W32.scaledPolynomialGrowth_eval_finrank k C s (C * n + E)]
        exact_mod_cast hup n)
  rw [hdim, ← hdeg, hqd]
  norm_cast

theorem exists_prime_hilbert_polynomial_with_dimension
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule σ k))
    (i : σ) (hi : MvPolynomial.X i ∉ P) :
    ∃ p : Polynomial ℚ,
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) =
        (Module.finrank k (quotientSection P n) : ℚ)) ∧
      (p.natDegree + 1 : WithBot ℕ∞) = ringKrullDim (MvPolynomial σ k ⧸ P) := by
  obtain ⟨p, N, hp⟩ := exists_homogeneous_hilbert_polynomial σ P hP
  have hp' (n : ℕ) (hn : N + 1 ≤ n) := (hp n (by omega)).symm
  exact ⟨p, ⟨N + 1, hp'⟩,
    prime_hilbert_natDegree_add_one_eq_krullDim P hP i hi p (N + 1) hp'⟩

end PiExponentJets.W24

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeHypersurfaceEquidimension
section
namespace OAI

namespace PiExponentJets.W24

variable (k σ : Type*) [Field k] [Finite σ]

theorem minimal_prime_hypersurface_dimension
    (P Q : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (f : MvPolynomial σ k) (hfP : f ∉ P)
    (hQ : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes)
    (s : ℕ)
    (hdim : ringKrullDim (MvPolynomial σ k ⧸ P) = ((s + 2 : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (MvPolynomial σ k ⧸ Q) = ((s + 1 : ℕ) : WithBot ℕ∞) := by
  let : Q.IsPrime := hQ.1.1
  have hd := polynomial_prime_pair_dimension k σ P Q (le_sup_left.trans hQ.1.2)
  rw [proper_prime_cut_relative_height_eq_one P Q f hfP hQ] at hd
  have he : ringKrullDim (MvPolynomial σ k ⧸ Q) + 1 =
      ((s + 1 : ℕ) : WithBot ℕ∞) + 1 := by
    calc
      ringKrullDim (MvPolynomial σ k ⧸ Q) + 1 =
          1 + ringKrullDim (MvPolynomial σ k ⧸ Q) := add_comm _ _
      _ = ringKrullDim (MvPolynomial σ k ⧸ P) := hd
      _ = ((s + 2 : ℕ) : WithBot ℕ∞) := hdim
      _ = ((s + 1 : ℕ) : WithBot ℕ∞) + 1 := by
        rw [show s + 2 = (s + 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
  exact ENat.WithBot.add_one_cancel.mp he

end PiExponentJets.W24

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProperHypersurfaceHilbert
section
namespace OAI

namespace PiExponentJets.W64

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Finite σ]

omit [Finite σ] in
theorem prime_quotient_right_regular (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (f : MvPolynomial σ k) (hfP : f ∉ P) :
    IsRightRegular (Ideal.Quotient.mk P f) := by
  have hf0 : Ideal.Quotient.mk P f ≠ 0 := by
    intro hz
    exact hfP (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  intro x y hxy
  exact mul_right_cancel₀ hf0 hxy

theorem regular_hypersurface_polynomial_eventually
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hreg : IsRightRegular (Ideal.Quotient.mk I f))
    (p : Polynomial ℚ) (N : ℕ)
    (hP : ∀ n : ℕ, N < n →
      (Module.finrank k (quotientSection I n) : ℚ) = p.eval (n : ℚ)) :
    ∀ n : ℕ, N+d < n →
      (Module.finrank k (quotientSection (Ideal.span {f} ⊔ I) n) : ℚ) =
        (p-shiftHilbertPolynomial p d).eval (n : ℚ) := by
  intro n hn
  have hdn : d ≤ n := by omega
  have hnP : N < n := by omega
  have hnshift : N < n-d := by omega
  have h := regular_hilbert_step I hI f hf hreg (n-d)
  rw [Nat.sub_add_cancel hdn] at h
  have hc : (Module.finrank k (quotientSection (Ideal.span {f} ⊔ I) n) : ℚ) +
      (Module.finrank k (quotientSection I (n-d)) : ℚ) =
      (Module.finrank k (quotientSection I n) : ℚ) := by
    exact_mod_cast h
  rw [hP n hnP, hP (n-d) hnshift] at hc
  rw [Polynomial.eval_sub, shiftHilbertPolynomial_eval p d n hdn]
  exact eq_sub_of_add_eq hc

theorem prime_hypersurface_actual_hilbert_degree
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hfP : f ∉ P) (hd : 0 < d)
    (p : Polynomial ℚ) (N s : ℕ)
    (hp : ∀ n : ℕ, N < n →
      (Module.finrank k (quotientSection P n) : ℚ) = p.eval (n : ℚ))
    (hdegree : p.natDegree = s+1) :
    ∃ q : Polynomial ℚ,
      (∃ M : ℕ, ∀ n : ℕ, M < n →
        (Module.finrank k (quotientSection (Ideal.span {f} ⊔ P) n) : ℚ) = q.eval (n : ℚ)) ∧
      q.natDegree = s ∧
      q.leadingCoeff * (q.natDegree.factorial : ℚ) =
        (d : ℚ) * (p.leadingCoeff * (p.natDegree.factorial : ℚ)) := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  refine ⟨p-Polynomial.taylor (-(d : ℚ)) p, ⟨N+d, ?_⟩,
    (PiExponentJets.W27.backward_difference_degree_and_leading p s hdegree (d : ℚ) hdq).1,
    PiExponentJets.W27.backward_difference_multiplicity p s hdegree (d : ℚ) hdq⟩
  intro n hn
  rw [PiExponentJets.W27.backward_difference_eq_comp]
  exact regular_hypersurface_polynomial_eventually P hP f hf
    (prime_quotient_right_regular P f hfP) p N hp n hn

end PiExponentJets.W64

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionFormula
section
namespace OAI

namespace PiExponentJets.W28.LocalIntersection

open scoped BigOperators

variable {A : Type*} [CommRing A] [IsNoetherianRing A]

theorem minimalPrimeCutSum_quotient (I : Ideal A) (x : A) :
    minimalPrimeCutSum I x =
      minimalPrimeCutSum (⊥ : Ideal (A ⧸ I)) (Ideal.Quotient.mk I x) := by
  classical
  let : Fintype I.minimalPrimes :=
    (I.finite_minimalPrimes_of_isNoetherianRing A).fintype
  let : Fintype (minimalPrimes (A ⧸ I)) :=
    ((⊥ : Ideal (A ⧸ I)).finite_minimalPrimes_of_isNoetherianRing (A ⧸ I)).fintype
  symm
  unfold minimalPrimeCutSum
  apply Fintype.sum_equiv (quotientMinimalPrimesEquiv I)
  intro Q
  let P := (quotientMinimalPrimesEquiv I Q).val
  let : P.IsPrime := (quotientMinimalPrimesEquiv I Q).property.1.1
  let : Q.val.IsPrime := Q.property.1.1
  have hIP : I ≤ P := (quotientMinimalPrimesEquiv I Q).property.1.2
  have hmap : P.map (Ideal.Quotient.mk I) = Q.val :=
    Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective Q.val
  have hc := quotient_prime_cut_length I P hIP x
  rw [hmap] at hc
  exact congrArg₂ HMul.hMul (quotient_minimal_local_length I Q).symm hc.symm

omit [IsNoetherianRing A] in
theorem quotient_parameter_mem_nonZeroDivisors (I : Ideal A) (x : A)
    (hregular : Function.Injective (quotientMul I x)) :
    Ideal.Quotient.mk I x ∈ nonZeroDivisors (A ⧸ I) := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro y hy
  apply hregular
  change x • y = x • (0 : A ⧸ I)
  rw [smul_zero, Algebra.smul_def]
  exact hy

theorem local_onecut_length [IsLocalRing A]
    (I : Ideal A) (x : A) (hdim : ringKrullDim (A ⧸ I) = 1)
    (hregular : Function.Injective (quotientMul I x)) :
    Module.length A (A ⧸ (I ⊔ Ideal.span {x})) = minimalPrimeCutSum I x := by
  have hnot : ¬ Subsingleton (A ⧸ I) := by
    intro hsub
    let := hsub
    have hbot : ringKrullDim (A ⧸ I) = ⊥ := ringKrullDim_eq_bot_of_subsingleton
    rw [hdim] at hbot
    exact WithBot.one_ne_bot hbot
  let : Nontrivial (A ⧸ I) := not_subsingleton_iff_nontrivial.mp hnot
  let : IsLocalRing (A ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let : Ring.KrullDimLE 1 (A ⧸ I) := Ring.krullDimLE_iff.mpr hdim.le
  calc
    Module.length A (A ⧸ (I ⊔ Ideal.span {x})) =
        Module.length (A ⧸ I) ((A ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I x}) :=
      quotient_principal_cut_length I x
    _ = minimalPrimeCutSum (⊥ : Ideal (A ⧸ I)) (Ideal.Quotient.mk I x) :=
      regular_ring_onecut_length _ (quotient_parameter_mem_nonZeroDivisors I x hregular)
    _ = minimalPrimeCutSum I x := (minimalPrimeCutSum_quotient I x).symm

theorem localOneCutLengthStatement_proved [IsLocalRing A] :
    LocalOneCutLengthStatement A := by
  intro I x hdim hregular _hprimary _hradical
  exact local_onecut_length I x hdim hregular

end PiExponentJets.W28.LocalIntersection

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.LocalizedOneCutPropagation
section
namespace OAI

namespace PiExponentJets.W22

open PiExponentJets.W28.LocalIntersection
open scoped BigOperators Classical

variable {A : Type*} [CommRing A] [IsNoetherianRing A]

noncomputable def globalParentCutSum (I Q : Ideal A) [Q.IsPrime] (x : A) : ℕ∞ :=
  ∑ P : MinimalParentsBelow I Q,
    Module.length (Localization.AtPrime P.val)
      (Localization.AtPrime P.val ⧸ I.map (algebraMap A (Localization.AtPrime P.val))) *
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ (P.val ⊔ Ideal.span {x}).map
        (algebraMap A (Localization.AtPrime Q)))

omit [IsNoetherianRing A] in
theorem localization_map_cut (I Q : Ideal A) [Q.IsPrime] (x : A) :
    (I ⊔ Ideal.span {x}).map (algebraMap A (Localization.AtPrime Q)) =
      I.map (algebraMap A (Localization.AtPrime Q)) ⊔
        Ideal.span {algebraMap A (Localization.AtPrime Q) x} := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]

theorem minimalPrimeCutSum_localization (I Q : Ideal A) [Q.IsPrime] (x : A) :
    minimalPrimeCutSum (I.map (algebraMap A (Localization.AtPrime Q)))
      (algebraMap A (Localization.AtPrime Q) x) = globalParentCutSum I Q x := by
  classical
  let : Fintype (I.map (algebraMap A (Localization.AtPrime Q))).minimalPrimes :=
    ((I.map (algebraMap A (Localization.AtPrime Q))).finite_minimalPrimes_of_isNoetherianRing
      (Localization.AtPrime Q)).fintype
  unfold minimalPrimeCutSum globalParentCutSum
  apply Fintype.sum_equiv (localizedMinimalPrimesEquiv I Q)
  intro p
  let : p.val.IsPrime := p.property.1.1
  have htower := localPrimeTower_quotient_length Q p.val I
  have hcut :
      ((p.val.comap (algebraMap A (Localization.AtPrime Q))) ⊔ Ideal.span {x}).map
        (algebraMap A (Localization.AtPrime Q)) =
      p.val ⊔ Ideal.span {algebraMap A (Localization.AtPrime Q) x} := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton,
      IsLocalization.map_under Q.primeCompl (Localization.AtPrime Q) p.val]
  have hcutlen := congrArg
    (fun K : Ideal (Localization.AtPrime Q) =>
      Module.length (Localization.AtPrime Q) (Localization.AtPrime Q ⧸ K)) hcut
  exact congrArg₂ HMul.hMul htower.symm hcutlen.symm

theorem localized_onecut_parent_recurrence
    (I Q : Ideal A) [Q.IsPrime] (x : A)
    (hdim : ringKrullDim (Localization.AtPrime Q ⧸
      I.map (algebraMap A (Localization.AtPrime Q))) = 1)
    (hregular : Function.Injective
      (quotientMul (I.map (algebraMap A (Localization.AtPrime Q)))
        (algebraMap A (Localization.AtPrime Q) x))) :
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ (I ⊔ Ideal.span {x}).map
        (algebraMap A (Localization.AtPrime Q))) = globalParentCutSum I Q x := by
  rw [localization_map_cut]
  exact (local_onecut_length _ _ hdim hregular).trans
    (minimalPrimeCutSum_localization I Q x)

end PiExponentJets.W22

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.RegularSequenceDualExactness
section
namespace OAI

noncomputable section
namespace PiExponentSiegelAux.W30
open Module
open scoped Pointwise
universe u
variable {R : Type u} [CommRing R]

theorem iterateScalarCones_dual_low_exact (rs : List R) (n : ℕ)
    (P : ChainComplex (ModuleCat.{u} R) ℕ) (I : Ideal R)
    (e : P.X (n + 1) ≃ₗ[R] R)
    (hbound : ∀ k, n + 1 < k → Subsingleton (P.X k))
    (hinj : Function.Injective (P.d 1 0).hom.dualMap)
    (hlow : ∀ k, k < n → LinearMap.range (P.d (k + 1) k).hom.dualMap =
      LinearMap.ker (P.d (k + 2) (k + 1)).hom.dualMap)
    (hI : LinearMap.range
      ((W31.topDualCoordinate e).toLinearMap.comp (P.d (n + 1) n).hom.dualMap) = I)
    (hreg : RingTheory.Sequence.IsRegular (R ⧸ I) rs) :
    ∀ k, k + 1 < n + 1 + rs.length →
      LinearMap.range ((iterateScalarCones P rs).d (k + 1) k).hom.dualMap =
        LinearMap.ker ((iterateScalarCones P rs).d (k + 2) (k + 1)).hom.dualMap := by
  induction rs generalizing n P I with
  | nil =>
    intro k hk
    exact hlow k (by simpa using hk)
  | cons r rs ih =>
    let P' := scalarConeComplex P r
    let I' := I ⊔ Ideal.span {r}
    let e' : P'.X (n + 2) ≃ₗ[R] R :=
      (W31.scalarConeTopEquiv P r (n + 1) hbound).trans e
    let π : Dual R (P.X (n + 1)) →ₗ[R] (R ⧸ I) :=
      I.mkQ.comp (W31.topDualCoordinate e).toLinearMap
    have hπ : LinearMap.range (P.d (n + 1) n).hom.dualMap = LinearMap.ker π :=
      coordinate_quotient_exact _ (W31.topDualCoordinate e) I hI
    have hr : IsSMulRegular (R ⧸ I) r :=
      ((RingTheory.Sequence.isRegular_cons_iff (R ⧸ I) r rs).mp hreg).1
    have htail : RingTheory.Sequence.IsRegular (R ⧸ I') rs :=
      PiExponentJets.RegularSequenceQuotientTail.regular_quotient_tail I r rs hreg
    have hbound' : ∀ k, n + 2 < k → Subsingleton (P'.X k) :=
      scalarCone_bounded P r (n + 1) hbound
    have hinj' : Function.Injective (P'.d 1 0).hom.dualMap :=
      scalarCone_dual_zero_injective P r hinj
    have hlow' : ∀ k, k < n + 1 → LinearMap.range (P'.d (k + 1) k).hom.dualMap =
        LinearMap.ker (P'.d (k + 2) (k + 1)).hom.dualMap :=
      scalarCone_dual_low_exact P r n π hinj hlow hπ hr
    have hI' : LinearMap.range
        ((W31.topDualCoordinate e').toLinearMap.comp (P'.d (n + 2) (n + 1)).hom.dualMap) = I' :=
      scalarCone_top_dual_image P r n hbound e I hI
    have h := ih (n + 1) P' I' e' hbound' hinj' hlow' hI' htail
    intro k hk
    exact h k (by simp only [List.length_cons] at hk; omega)

theorem regularSequenceComplex_dual_low_exact (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (n : ℕ) (hn : n + 1 < rs.length) :
    LinearMap.range ((regularSequenceComplex rs).d (n + 1) n).hom.dualMap =
      LinearMap.ker ((regularSequenceComplex rs).d (n + 2) (n + 1)).hom.dualMap := by
  cases rs with
  | nil => simp at hn
  | cons r rs =>
    obtain ⟨hr, htail⟩ := (RingTheory.Sequence.isRegular_cons_iff R r rs).mp hreg
    have hJ : r • (⊤ : Submodule R R) = Ideal.span ({r} : Set R) := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul]
      exact Ideal.mul_top _
    change RingTheory.Sequence.IsRegular (R ⧸ (r • (⊤ : Submodule R R))) rs at htail
    rw [hJ] at htail
    let E := emptyKoszulComplex (R := R)
    have hb : ∀ k, 0 < k → Subsingleton (E.X k) :=
      fun k hk => regularSequenceComplex_bounded ([] : List R) k hk
    let P := scalarConeComplex E r
    let e : P.X 1 ≃ₗ[R] R :=
      (W31.scalarConeTopEquiv E r 0 hb).trans (LinearEquiv.refl R R)
    have hbound : ∀ k, 1 < k → Subsingleton (P.X k) :=
      scalarCone_bounded E r 0 hb
    have hinj : Function.Injective (P.d 1 0).hom.dualMap :=
      scalarCone_dual_zero_injective_of_regular E r hr
    have hlow : ∀ k, k < 0 → LinearMap.range (P.d (k + 1) k).hom.dualMap =
        LinearMap.ker (P.d (k + 2) (k + 1)).hom.dualMap := by
      intro k hk
      omega
    have hI : LinearMap.range
        ((W31.topDualCoordinate e).toLinearMap.comp (P.d 1 0).hom.dualMap) =
          Ideal.span ({r} : Set R) :=
      scalarCone_first_top_dual_image E r hb (LinearEquiv.refl R R)
    have h := iterateScalarCones_dual_low_exact rs 0 P (Ideal.span {r})
      e hbound hinj hlow hI htail
    exact h n (by simp only [List.length_cons] at hn; omega)

end PiExponentSiegelAux.W30

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.RegularSequenceLowExt
section
namespace OAI

noncomputable section
namespace PiExponentSiegelAux.W30
open CategoryTheory CategoryTheory.Abelian
universe u
variable {R : Type u} [CommRing R]

theorem regularSequenceQuotientExt_positive_below_length (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (n : ℕ) (hn : n + 1 < rs.length) :
    Subsingleton (Ext (ModuleCat.of R (R ⧸ Ideal.ofList rs)) (ModuleCat.of R R) (n + 1)) :=
  W31.regularSequenceQuotientExt_of_dual_exact rs hreg n
    (regularSequenceComplex_dual_low_exact rs hreg n hn)

theorem regularSequenceQuotientExt_zero (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (hne : rs ≠ []) :
    Subsingleton (Ext (ModuleCat.of R (R ⧸ Ideal.ofList rs)) (ModuleCat.of R R) 0) := by
  let := regularSequenceQuotient_dual_subsingleton rs hreg hne
  refine ⟨fun a b => Ext.homEquiv₀.injective ?_⟩
  apply ModuleCat.hom_ext
  exact Subsingleton.elim _ _

theorem regularSequenceQuotientExt_below_length (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (n : ℕ) (hn : n < rs.length) :
    Subsingleton (Ext (ModuleCat.of R (R ⧸ Ideal.ofList rs)) (ModuleCat.of R R) n) := by
  cases n with
  | zero =>
    apply regularSequenceQuotientExt_zero rs hreg
    intro h
    simp [h] at hn
  | succ n => exact regularSequenceQuotientExt_positive_below_length rs hreg n hn

theorem residueFieldExt_below_regular_length [IsLocalRing R] (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs)
    (hmax : Ideal.ofList rs = IsLocalRing.maximalIdeal R)
    (n : ℕ) (hn : n < rs.length) :
    Subsingleton (Ext (ModuleCat.of R (IsLocalRing.ResidueField R)) (ModuleCat.of R R) n) := by
  change Subsingleton (Ext (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) (ModuleCat.of R R) n)
  rw [← hmax]
  exact regularSequenceQuotientExt_below_length rs hreg n hn

end PiExponentSiegelAux.W30

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.PolynomialLocalLowExt
section
namespace OAI

noncomputable section
namespace PiExponentSiegelAux.W30
open CategoryTheory CategoryTheory.Abelian
universe u

theorem polynomialLocal_residueExt_below_height
    (K : Type u) [Field K] (n : ℕ)
    (Q : Ideal (MvPolynomial (Fin n) K)) [Q.IsPrime]
    (i : ℕ) (hi : (i : ℕ∞) < Q.height) :
    Subsingleton (Ext
      (ModuleCat.of (Localization.AtPrime Q)
        (IsLocalRing.ResidueField (Localization.AtPrime Q)))
      (ModuleCat.of (Localization.AtPrime Q) (Localization.AtPrime Q)) i) := by
  obtain ⟨h, hh, xs, hlen, hreg, hmax⟩ :=
    PiExponentJets.PolynomialLocalResidueResolution.exists_regularParameters_actual_height K n Q
  apply residueFieldExt_below_regular_length xs hreg hmax i
  rw [hlen]
  exact ENat.natCast_lt_natCast.mp (by simpa only [hh] using hi)

end PiExponentSiegelAux.W30

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.RegularParameterSelection
section
namespace OAI

noncomputable section
universe u
open IsLocalRing RingTheory.Sequence CategoryTheory CategoryTheory.Abelian
namespace PiExponentSiegel.W58

variable (k : Type u) [Field k] (n : ℕ)
variable (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime]

theorem polynomialLocal_regular_prefix_maximal_not_associated
    (rs : List (Localization.AtPrime P))
    (hreg : IsRegular (Localization.AtPrime P) rs)
    (hshort : (rs.length : ℕ∞) < P.height) :
    ¬ IsAssociatedPrime (maximalIdeal (Localization.AtPrime P))
      (Localization.AtPrime P ⧸ Ideal.ofList rs) := by
  intro hass
  obtain ⟨i, hi, hnonzero⟩ :=
    PiExponentJets.W18.regular_sequence_associatedPrime_ext_obstruction
      rs hreg (maximalIdeal (Localization.AtPrime P)) hass
  have hile : (i : ℕ∞) ≤ rs.length := by exact_mod_cast hi
  have hvanish := PiExponentSiegelAux.W30.polynomialLocal_residueExt_below_height
    k n P i (hile.trans_lt hshort)
  change Subsingleton (Ext
    (ModuleCat.of (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ maximalIdeal (Localization.AtPrime P)))
    (ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P)) i) at hvanish
  exact hnonzero hvanish

variable [Infinite k]

theorem polynomialLocal_exists_constant_regular_parameters
    {J : Type*} (generators : J → Localization.AtPrime P)
    (hrad : (Ideal.span (Set.range generators)).radical =
      maximalIdeal (Localization.AtPrime P))
    (h : ℕ) (hheight : P.height = (h : ℕ∞)) :
    ∃ cs : List (J →₀ k), cs.length = h ∧
      IsRegular (Localization.AtPrime P)
        (cs.map (Finsupp.linearCombination k generators)) ∧
      Ideal.ofList (cs.map (Finsupp.linearCombination k generators)) ≤
        Ideal.span (Set.range generators) ∧
      (Ideal.ofList (cs.map (Finsupp.linearCombination k generators))).radical =
        maximalIdeal (Localization.AtPrime P) := by
  apply exists_constant_regular_parameters_of_no_maximal_associated
    (k := k) generators hrad h
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P), hheight]
    rfl
  · intro rs hreg hshort
    apply polynomialLocal_regular_prefix_maximal_not_associated k n P rs hreg
    rw [hheight]
    exact_mod_cast hshort

theorem polynomialLocal_exists_constant_regular_parameters_actual_height
    {J : Type*} (generators : J → Localization.AtPrime P)
    (hrad : (Ideal.span (Set.range generators)).radical =
      maximalIdeal (Localization.AtPrime P)) :
    ∃ h : ℕ, P.height = (h : ℕ∞) ∧
      ∃ cs : List (J →₀ k), cs.length = h ∧
        IsRegular (Localization.AtPrime P)
          (cs.map (Finsupp.linearCombination k generators)) ∧
        Ideal.ofList (cs.map (Finsupp.linearCombination k generators)) ≤
          Ideal.span (Set.range generators) ∧
        (Ideal.ofList (cs.map (Finsupp.linearCombination k generators))).radical =
          maximalIdeal (Localization.AtPrime P) := by
  obtain ⟨h, hh, _⟩ :=
    PiExponentJets.PolynomialLocalResidueResolution.exists_regularParameters_actual_height k n P
  exact ⟨h, hh, polynomialLocal_exists_constant_regular_parameters k n P generators hrad h hh⟩

theorem polynomialLocal_exists_degree_bounded_regular_parameters
    {J : Type*} (f : J → MvPolynomial (Fin n) k) (d h : ℕ)
    (hdegree : ∀ j, (f j).totalDegree ≤ d)
    (hheight : P.height = (h : ℕ∞))
    (hrad : ((Ideal.span (Set.range f)).map
      (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P))).radical =
        maximalIdeal (Localization.AtPrime P)) :
    ∃ cs : List (J →₀ k), cs.length = h ∧
      let gs := cs.map (Finsupp.linearCombination k f)
      gs.length = h ∧
      (∀ g ∈ gs, g.totalDegree ≤ d) ∧
      Ideal.ofList gs ≤ Ideal.span (Set.range f) ∧
      IsRegular (Localization.AtPrime P)
        (gs.map (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P))) ∧
      ((Ideal.ofList gs).map
        (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P))).radical =
          maximalIdeal (Localization.AtPrime P) := by
  let φ : MvPolynomial (Fin n) k →ₐ[k] Localization.AtPrime P :=
    IsScalarTower.toAlgHom k (MvPolynomial (Fin n) k) (Localization.AtPrime P)
  have hgen : (Ideal.span (Set.range (φ ∘ f))).radical =
      maximalIdeal (Localization.AtPrime P) := by
    change (Ideal.span (Set.range
      (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P) ∘ f))).radical = _
    simpa only [Ideal.map_span, ← Set.range_comp] using hrad
  obtain ⟨cs, hlen, hreg, _, hmax⟩ :=
    polynomialLocal_exists_constant_regular_parameters k n P (φ ∘ f) hgen h hheight
  have hmap : (cs.map (Finsupp.linearCombination k f)).map
      (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P)) =
      cs.map (Finsupp.linearCombination k (φ ∘ f)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro c _
    exact Finsupp.apply_linearCombination k φ.toLinearMap f c
  refine ⟨cs, hlen, by simpa only [List.length_map] using hlen, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
    exact PiExponentJets.W22.linearCombination_totalDegree_le f c hdegree
  · apply Ideal.span_le.mpr
    intro g hg
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
    exact PiExponentJets.W22.linearCombination_mem_ideal f c _
      (fun j => Ideal.subset_span (Set.mem_range_self j))
  · rwa [hmap]
  · rwa [Ideal.map_ofList, hmap]

end PiExponentSiegel.W58

end

end OAI
end
