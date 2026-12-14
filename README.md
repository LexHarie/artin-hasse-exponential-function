# The Artin–Hasse exponential

Lex Harie Pisco

[Read the paper (PDF)](artin-hasse-function.pdf) · [LaTeX source](artin-hasse-function.tex) · [Main theorem](Unconditional/Proof/Complete.lean#L103) · [Proof audit](Unconditional/audit.txt)

**Theorem 1.1.** For every prime $p$, every positive integer $r$ and every nonzero integer $k$, the Artin–Hasse value $E(p^r)^k$ is transcendental over $\mathbb{Q}$. In particular, $E(p^r)^k$ is rational exactly when $k=0$.

The two exponents play different roles. For $p=2$, taking $r=2$ gives the input $4$, while taking $k=2$ squares the output. The theorem covers both $E(4)$ and $E(2)^2$. At $2$ the Artin–Hasse series gives **7 modulo 8**, while evaluating the inner series first and then exponentiating gives **1 modulo 8**. Why do their squares agree?

[Sections 7.2–7.3](artin-hasse-function.pdf#page=14) give the deduction. The exponents $e_j=rp^j-j$ in $L(p^r)$ satisfy $e_{m+1}-pe_m=(p-1)m-1$, independently of $r$. The resulting [integer approximations](Unconditional/ArtinHasse/PrimePowers.lean) to $pL(p^r)$ contradict the bound in Theorem 7.2 if $E(p^r)$ is algebraic. Section 9 proves that bound.

## Reading the paper

Page 2 compares the closest logarithm estimates and describes the use of AI in the proofs, computations and writing. The [literature review (PDF)](LITERATURE-REVIEW.pdf) and its [Markdown source](LITERATURE-REVIEW.md) give the detailed comparison, including the role of the field height and conjugate rank. The search focused on $r=1$ and Theorem 7.2. It did not establish priority.

| Sections | Question |
| --- | --- |
| 1–3 | How do coefficient calculations differ from evaluation in a complete field? |
| 4–5 | Why do the denominators cancel, and why does taking the $p$th power resolve the discrepancy at 2? |
| 6 | How much can 256 digits establish about a rational approximation? |
| 7–9 | Why do the gaps in $pL(p^r)$ force transcendence? How does one determinant control all conjugates? |
| 10–11 | What changes if we vary the input or prescribe a rational output? |

Appendix A gives bounds on coefficient recurrences. Appendix B proposes a stronger estimate using repeated centres. The main theorem is independent of that proposal and of the Schanuel hypothesis used for twists in Section 10. Appendix C explains how to check the numerical tables.

## Reproduce the calculations

Use Python 3.9 or later. Both programs use the standard library.

```sh
python3 experiments.py
python3 verify.py
```

[The data](certificates.json) include residues, coefficient sequences, and lattice bases for 2, 3, 5, and 7. The independent checks compare all 16 supplied residue certificates with the data used in the proof projects. To regenerate the data, run `python3 experiments.py --json > regenerated.json` and compare it with `certificates.json`.

## Build the paper

```sh
mkdir -p build
tectonic --outdir build artin-hasse-function.tex
```

The tables and bibliography are included in the TeX file. The PDF in this repository was built with Tectonic.

---

The main theorem was verified in Lean 4. See the [main proof project](Unconditional/README.md), [supporting results](Lean/README.md), and [source credits](Unconditional/NOTICE).
