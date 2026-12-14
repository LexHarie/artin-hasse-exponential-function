# Transcendence of Artin–Hasse values at powers of the prime

[Proof/Complete.lean](Proof/Complete.lean) proves the main theorem for every prime $p$, every positive integer $r$ and every nonzero integer $k$. The prime $p$ defines both the Artin–Hasse series and the field $\mathbb{Q}_p$ in which we evaluate it. Algebraicity and rationality are over $\mathbb{Q}$.

## What is proved

* [ArtinHasse.E_prime_power_zpow_transcendental](Proof/Complete.lean#L103) proves Theorem 1.1 for $E(p^r)^k$, including negative $k$. **ArtinHasse.E_prime_power_transcendental** handles $E(p^r)$ itself.
* **ArtinHasse.algebraic_prime_power_iff** proves that $E(p^r)^k$ is algebraic exactly when $k=0$.
* **ArtinHasse.algebraic_exponential_estimate** proves Theorem 7.2. If $z\in p^2\mathbb Z_p$ and $\exp_p(z)$ is algebraic, then $A^2\lvert z-A\rvert_p\ge1$ for all sufficiently large positive integers $A$.
* [ArtinHasse.rational_prime_power_iff](Proof/Complete.lean#L126) proves Theorem 8.3 directly from the rational determinant bound. The proof uses the prime-power approximations and **ArtinHasse.power_relative**. It does not invoke Theorem 7.2.

For $r=1$ the original statements remain available as **E_p_transcendental**, **E_p_zpow_transcendental**, **algebraic_power_iff**, **rational_power_iff** and **E_p_irrational** in the ArtinHasse namespace. **ArtinHasse.rational_exponential_estimate** treats the logarithm of a positive rational different from 1.

The dependency audit in [audit.txt](audit.txt) prints the theorem types and axiom sets. An explicit hypothesis would appear in the type even if it did not appear in the axiom list.

## From Theorem 7.2 to Theorem 1.1

The [proof](Proof/Complete.lean#L82) applies Theorem 7.2 to $z_r=pL(p^r)$ for $r\ge1$. The input $1=p^0$ is outside the open unit disc of convergence.

[PrimePowers](ArtinHasse/PrimePowers.lean) proves $E(x)^p=\exp_p(pL(x))$ for $\lvert x\rvert_p\le p^{-1}$ by bounding the series by those at $x=p$. It writes $r=t+1$ so the exponent $e_j=rp^j-j$ becomes $(p^j-j)+tp^j$. For the positive integers $A_m=p\sum_{j=0}^m p^{e_j}$ the estimates are

$$
A_m\le 2p^{e_m+1},\qquad
\lvert z_r-A_m\rvert_p\le p^{-1-e_{m+1}},\qquad
e_{m+1}-pe_m=(p-1)m-1.
$$

Consequently $A_m^2\lvert z_r-A_m\rvert_p\le A_m^p\lvert z_r-A_m\rvert_p\le (2p)^p p^{-(p-1)m}\to0$. Theorem 7.2 contradicts algebraicity of $\exp_p(z_r)=E(p^r)^p$. Algebraicity of a nonzero integer power would imply algebraicity of $E(p^r)$ by inversion and passage to a root. The proof includes $p=2$ and uses no stronger estimate from Appendix B.

The final example in [Audit.lean](Audit.lean) states the result directly in terms of the coefficients of the formal exponential, with independent parameters $r$ and $k$.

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

The audit checks 53 declarations and also tests the conclusions using the coefficient series for the formal exponential. It includes the definition of the series and the identification AH_eq_formalExp. No Schanuel, Mahler, Subspace Theorem or adelic inequality hypothesis enters the final result. The audit and the proof can be reviewed independently of the manuscript.

Some source comments retain the numbering of an earlier draft. The current manuscript develops the rational determinant in Section 8 and the algebraic case in Section 9.

## Verification

Use the pinned Lean 4.34.1 toolchain. Mathlib is pinned to d13f23b723b8a846827a245b89c10fc7d3f11612 for compatibility with the geometry formalization. The [supporting project](../Lean) uses Lean 4.36.0. From this directory, use the executable Verify.command or run

```sh
lake exe cache get
lake build Proof.Complete
lake env lean Audit.lean
```

On a clean checkout the first build requires network access for Mathlib and a substantial local compile. Lake can resume after interruption. The build emits some linter and deprecation warnings. The audit can be run separately once the build succeeds. Only source files, notices and the audit are distributed in the archive. See NOTICE for attribution and changes.
