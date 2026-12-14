# Artin–Hasse in Lean 4

The library builds the Artin–Hasse exponential from its coefficients. It proves the identification with the formal exponential, integrality, characteristic-zero transcendence, nonrationality after reduction and the exact convergence domain. It also studies evaluation and finite approximation.

The [main theorem for every $r\ge1$](../Unconditional/Proof/Complete.lean#L103) is in the separate [Unconditional project](../Unconditional/README.md). Cross-references in older source comments use the previous manuscript numbering. The integer estimates are now in Sections 7–9 and the recurrence bounds in Appendix A.

## Reproduce the verification

Run [Verify.command](Verify.command) with Git and a Lean installation managed by elan, or use the commands below. The toolchain file selects Lean 4.36.0 and the manifest pins Mathlib at commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Run these commands from the directory containing lakefile.toml.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command downloads precompiled Mathlib dependencies. If you already have these dependencies, you can skip it. Dependencies and compiled objects are excluded from this package. The library has no external data dependency at build time.

Open [Audit.lean](Audit.lean) for the list of checks or [audit.txt](audit.txt) for the recorded output. The 106 declarations audited depend only on Lean's standard axioms of propositional extensionality, classical choice and quotient soundness. A theorem may still have hypotheses. Read the printed statement to see them.

## Guide to the proofs

All declarations below are in the ArtinHasse namespace.

| Module | Main result |
| --- | --- |
| [Series](ArtinHasse/Series.lean) | AH is the unique normalized solution of the Euler differential equation. AH_functional proves the product form of the functional equation. |
| [Exponential](ArtinHasse/Exponential.lean) | AH_eq_formalExp identifies the recursive construction with the exponential of the indicated logarithm by finite sums in each degree. |
| [Dwork](ArtinHasse/Dwork.lean) | dwork_iff proves both directions of the criterion with an integral multiplier. AH_integral gives a lift to the p-adic integers for every prime. |
| [Transcendence](ArtinHasse/Transcendence.lean) | AH_transcendental rules out polynomial relations over K[X] in characteristic zero. Clearing denominators gives this form for any relation over K(X). |
| [Gap](ArtinHasse/Gap.lean) | A gap in the support of the logarithmic derivative rules out rationality over any field. |
| [Reduction](ArtinHasse/Reduction.lean) | The reduction has no eventual recurrence. Infinitely many unit coefficients give divergence at every point on or outside the unit circle. The convergence equivalence holds in complete normed extensions. |
| [Values](ArtinHasse/Values.lean) | E_functional evaluates the identity by absolutely convergent Cauchy products. E_step treats positive multiples of p using a single exponential. |
| [Isometry](ArtinHasse/Isometry.lean) | E_isometry proves distance preservation in the open unit ball of the p-adic field. E_inverse uses contraction on a closed subball to prove existence and uniqueness. |
| [Orbit](ArtinHasse/Orbit.lean) | orbit_factor is unconditional. The at-most-one conclusions use the explicit Mahler hypothesis described below. |
| [Heights](ArtinHasse/Heights.lean) | E_truncation bounds the tail. irrational_iff_escapes says every bounded box eventually contains only the trivial relation exactly when the value is irrational. |
| [Certificates](ArtinHasse/Certificates.lean) | Two independent integer relations certify the common height bound of 10^38 for each of 16 supplied residues. The numerical tests use kernel reduction. |
| [Composition](ArtinHasse/Composition.lean) | Evaluates E(x)^p as exp_p(p L(x)) for inputs of norm 1/p, including p = 2. The rearrangement uses a summable double series. |
| [Lacunary](ArtinHasse/Lacunary.lean) | ell_gap rules out polynomial relations of degree at most p. ell_not_mem excludes subfields of degree at most p. |
| [Approximation](ArtinHasse/Approximation.lean) | Integer approximations to p L(p), the Subspace Theorem application and the separate sufficient estimate for irrationality. |
| [LocalLog](ArtinHasse/LocalLog.lean) | Defines unitLog by the actual logarithm series. Proves log(exp(z)) = z and exp(nz) = exp(z)^n on p²ℤₚ. |
| [Denominator](ArtinHasse/Denominator.lean) | Specializes the adelic inequality, proves Proposition 8.2 including z = 0, and deduces the $r=1$ case of Theorem 8.3 for all integer powers. |
| [TwoPlaces](ArtinHasse/TwoPlaces.lean) | Expands the determinant by rows, bounds its absolute values and proves the obstruction for a nonsingular integer matrix. |
| [Labels](ArtinHasse/Labels.lean) | Converts a finite real sum and a summable p-adic family into rank decompositions using term bounds and counts. |
| [Interpolation](ArtinHasse/Interpolation.lean) | Checks rescaling, the numerical cutoffs and the implication from interpolation data to the $r=1$ case of Theorem 8.3. |
| [Schanuel](ArtinHasse/Schanuel.lean) | Linear independence of the two blocks of inputs and the transcendence degree count by elimination. |
| [Roots](ArtinHasse/Roots.lean) | Applies the count to actual twisted Artin–Hasse values. Any given (p−1)-st root works. The degree is the degree of its minimal polynomial. |
| [Bridge](ArtinHasse/Bridge.lean) | Transports the ordinary exponential, the radius inequality and the generated field from the finite-tuple statement in Cp. |
| [Minor](ArtinHasse/Minor.lean) | A nonzero minor of full rank and divisibility of an integer determinant by expansion in the rows. |
| [Geometry](ArtinHasse/Geometry.lean) | Bounds the dimension of a kernel using the Frobenius norm. Bounds the chosen determinant by Hadamard and the arithmetic–geometric mean inequality. |
| [TwoErrors](ArtinHasse/TwoErrors.lean) | Rank.two_error_rank proves Proposition A.3 for the integer numerator A of Z = A / p^b. Rank.rank_48 uses exact inequalities. |
| [Windows](ArtinHasse/Windows.lean) | Reversed windows of a common order-d recurrence have rank at most d. Rank.recurrence_48 applies to at least 64 windows, including the 65 in the example. |
| [Triangular](ArtinHasse/Triangular.lean) | Nonsingularity of the coefficient matrix modulo p by Euler differentiation. Rank.prefix_order gives Corollary A.2 and Rank.prefix_256 yields 65 at p = 2. |

## Mathematical inputs and limits

The orbit theorem takes the transcendence of exp_p(−p²) over the rationals as a parameter. The function expNegPSq is defined by its actual infinite sum. Lean proves the implication for all positive multiples of p and their orbits, including every fixed positive power of the values. The orbit calculation alone does not decide the first value. Sections 7–9 use a different argument.

The certificate names ep, square, double and inverse correspond to E(p), E(p)², E(2p) and the inverse image of 1+p. Their suffix is the prime. Each theorem excludes every nonzero pair of smaller height for its displayed integer residue modulo p^256. The derivation of these integers from the analytic values is outside Lean. In the full research package, run the parent directory's verify.py to cross-check the integer inputs and the tables.

### The logarithm and the exponential

The elementary bound ell_gap, the approximation theorem scaled_ell_approximations and the reduction consequence_of_algebraic_power use no external arithmetic assumption. The conclusion ell_transcendental uses SubspaceInput, the two-dimensional instance of [Schlickewei’s theorem in Evertse’s notes, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf). The linear forms are X, Y at infinity and X − zY, Y at p. The input states the finite union of lines conclusion for primitive vectors (A, 1).

The older sufficient condition in irrational_power_of_log_bound ranges over every algebraic exponential, as in Theorem 7.2. This earlier project takes the estimate as an assumption. The [main project](../Unconditional/Proof/Complete.lean) proves it. The [measure in Theorem 3.5](https://github.com/openai/math/blob/main/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf) has a different rate.

### Irrationality of the individual powers

The classification is that E(p)^n belongs to the image of ℚ in ℚₚ exactly when n = 0. The main declarations have the following explicit mathematical inputs.

| Theorem | Input | What the proof checks |
| --- | --- | --- |
| rational_zpow_iff | AdelicDenominator p | From [Theorem 3, equation (12), page 12](https://aixiv.online/pdf/2612.02326#page=12) for S = {p}, D empty and positive rational principal units, take b = 1 and ε = 1. The factor b/B supplies the extra power at p = 2. |
| rational_zpow_of_interpolation | InterpolationInput p | Starting with the matrix construction of Section 8 for an arbitrary unbounded set of positive integers, derive the integer estimate by the product bound on its determinant. |
| rational_zpow_of_integer | IntegerLogEstimate p | From the common integer estimate, square a proposed rational power, apply the local inverse, and contradict scaled_ell_approximations. Inversion treats negative powers. |

The first input comes from an AI-authored, unrefereed preprint. The second input packages the construction of a nonsingular integral matrix with the stated coefficient estimates and counts. The audit prints every field of Rank.ExpansionData. The paper derives these data from [Liu, Jiang and Zhang, Corollary 4](https://arxiv.org/pdf/2610.10192v3#page=8), using the determinant method in [Krisman, Sections 3 and 4](https://hexagonmath.org/pdf/2612.00611v1) and the real estimate of the adelic preprint. The interpolation theorem, the selection of parameters and columns, and the construction and bounds of the analytic expansions have not been mechanized here.

Lean proves rescale_integer, Rank.real_expansion, Rank.padic_expansion, Rank.expansion_obstruction and integer_log_of_interpolation. In particular the rank losses, the factorial cost given the size hypothesis, the constants in the two cutoffs, and the strict determinant contradiction are checked. Each route is a conditional proof. The standard-axiom audit does not discharge its input.

### The two-block argument

The exact premise CpSchanuel is printed by the audit. It matches the finite-tuple bound on the exponential disk in [OpenAI’s theorem source](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean). The proof here starts from this proposition. It neither imports nor rebuilds OpenAI's separate 4.34.1 project. The application twisted_values_from_Cp proves the existence of an algebraically independent subset of the values with cardinality at least 2d − 1. The proof uses ell_gap and does not need SubspaceInput.

### Rank bounds

Rank.prefix_order works from the coefficients of reducedAH, including the proof of nonsingularity. It does not require Schmidt’s characteristic-zero determinant formula. Rank.two_error_rank takes the cleared approximation equation, the right inverse modulo p^q, and the error bound after multiplication by that inverse. The [matrix method in Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) is proved here for the paper’s matrix setting. General tensor comparisons and transfer theorems are outside this project.

The project also leaves the full external transcendence theorems, Kramer-Miller’s result and the exact lattice minima outside Lean.
