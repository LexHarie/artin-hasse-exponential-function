# Transcendence of the Artin–Hasse value and all its nonzero integer powers

Open [Proof/Complete.lean](Proof/Complete.lean) for the main results. The field is ℚₚ and the base field for rationality and algebraicity is ℚ. The evaluation E(p) is the sum of the Artin–Hasse series at the prime, including when p = 2.

## What is proved

* **ArtinHasse.E_p_transcendental** proves transcendence over ℚ for every prime p.
* **ArtinHasse.E_p_zpow_transcendental** proves the same for every nonzero integer power, including negative powers.
* **ArtinHasse.algebraic_power_iff** says E(p)^n is algebraic over ℚ exactly when n = 0.
* **ArtinHasse.algebraic_exponential_estimate** proves Theorem 7.2. If z belongs to p²ℤₚ and expₚ(z) is algebraic over ℚ, then A²‖z − A‖ₚ ≥ 1 for all sufficiently large positive integers A.

* **ArtinHasse.rational_power_iff** gives (∃ q : ℚ, (q : ℚ_[p]) = E (p : ℚ_[p]) ^ n) ↔ n = 0 for every prime p and every n : ℤ.
* **ArtinHasse.E_p_irrational** specializes to the first power.
* **ArtinHasse.rational_exponential_estimate** bounds integer approximations to w in the p²-ball when expₚ(w) is a positive rational different from 1.

The dependency audit in [audit.txt](audit.txt) prints the theorem types and axiom sets. An explicit hypothesis would appear in the type even if it did not appear in the axiom list.

## The earlier rational case

1. The files in ArtinHasse construct the series, establish integrality and convergence, and prove expₚ(p L(p)) = E(p)^p and the exceptional integer approximations to p L(p).
2. [Geometry](Proof/Geometry.lean) supplies a nonzero rational minor using the formal moving-centre theorem through the library of Krisman and the rational-log project. It passes the complex determinant through the exact coefficient map. The prime-adic series proof and determinant bound are in [RidoutPadic/Analytic](RidoutPadic/Analytic/Main.lean).
3. [Rows](Proof/Rows.lean), [Vector](Proof/Vector.lean), [Budget](Proof/Budget.lean) and [Bound](Proof/Bound.lean) give the ordinary absolute value estimate for integer approximants. A repeated finite label forces a determinant term to vanish. This supplies the extra saving needed at 2.
4. [Core](Proof/Core.lean), [Data](Proof/Data.lean) and [Select](Proof/Select.lean) choose parameters and prove the contradiction. The exponent for the approximation errors is 3/2. The real estimate brings the parameter to 5/2. The concrete matrix choices differ from the numerical example in Section 8.
5. [Apply](Proof/Apply.lean) identifies the exponential used in the determinant argument, applies the estimate after rescaling and handles negative powers. [Proof.lean](Proof.lean) discharges the matrix supply. No Schanuel, Mahler, Subspace Theorem or adelic inequality hypothesis occurs in the rationality classification.

## The algebraic case in Section 9

The hypotheses of [Algebraic](Proof/Algebraic.lean) are discharged in [Complete](Proof/Complete.lean). A single nonzero minor must satisfy determinant bounds at every embedding. At each embedding above p its rows can be grouped differently.

* [Places](Proof/Places.lean) passes to a normal closure. [Free](Proof/Free.lean) removes torsion from the conjugate group and supplies integer directions. [OneHeight](Proof/OneHeight.lean) and [Box](Proof/Box.lean) bound the size of integral multiples at every complex embedding.
* [Pairs](Proof/Pairs.lean), [Colours](Proof/Colours.lean), [Variance](Proof/Variance.lean), [Fibres](Proof/Fibres.lean), [Packing](Proof/Packing.lean), [Lattice](Proof/Lattice.lean) and [Code](Proof/Code.lean) construct the common set of exponent vectors and control all projections. The input directions need only be nonzero.
* [Parameters](Proof/Parameters.lean) verifies the simultaneous strict inequalities and the choice of rational cutoffs.
* [Ordinary](Proof/Ordinary.lean) checks the ordinary expansion with the horizontal degree as label. [LocalExpansion](Proof/LocalExpansion.lean) and [Embedded](Proof/Embedded.lean) give the analytic expansion for embedded centres with a multiplier in ℂₚ and the term bounds.
* [Norm](Proof/Norm.lean) proves singularity from the embedding bounds on the determinant of an algebraic-integer matrix.
* [Assemble](Proof/Assemble.lean) constructs the centres with simultaneous bounds. [JetMatrix](Proof/JetMatrix.lean), [AlgMatrix](Proof/AlgMatrix.lean) and [Cofinal](Proof/Cofinal.lean) transfer interpolation to the number field and clear the denominators.
* [AtInfinity](Proof/AtInfinity.lean) and [AtPrime](Proof/AtPrime.lean) bound the determinant, using [Ultra](Proof/Ultra.lean) for the ultrametric expansion. [Counting](Proof/Counting.lean) and [Conflict](Proof/Conflict.lean) compare these bounds with the norm obstruction.
* [Growth](Proof/Growth.lean), [Windows](Proof/Windows.lean), [SelectGrid](Proof/SelectGrid.lean) and [Exclude](Proof/Exclude.lean) make the choices simultaneously. [Complete](Proof/Complete.lean) handles the rescaling by e and proves the estimate and transcendence statements. The optional stronger estimate in Appendix B is outside this argument.

The audit checks 47 declarations and also tests the conclusion using the coefficient series for the formal exponential. It includes the definition of the series and the identification AH_eq_formalExp. No Schanuel, Mahler, Subspace Theorem or adelic inequality hypothesis enters the final result. The audit and the proof can be reviewed independently of the manuscript.

Some source comments retain the numbering of an earlier draft. The current manuscript develops the rational determinant in Section 8 and the algebraic case in Section 9.

## Verification

Use the pinned Lean 4.34.1 toolchain. Mathlib is pinned to d13f23b723b8a846827a245b89c10fc7d3f11612 for compatibility with the geometry formalization. The [supporting project](../Lean) uses Lean 4.36.0. From this directory, use the executable Verify.command or run

```sh
lake exe cache get
lake build Proof.Complete
lake env lean Audit.lean
```

On a clean checkout the first build requires network access for Mathlib and a substantial local compile. Lake can resume after interruption. The build emits some linter and deprecation warnings. The audit can be run separately once the build succeeds. Only source files, notices and the audit are distributed in the archive. See NOTICE for attribution and changes.
