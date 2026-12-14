# The Artin–Hasse exponential

Lex Harie Pisco

[Read the paper (PDF)](artin-hasse-function.pdf) · [LaTeX source](artin-hasse-function.tex) · [Main theorem](Unconditional/Proof/Complete.lean) · [Proof audit](Unconditional/audit.txt)

At the prime 2, the Artin–Hasse series gives **7 modulo 8**. Summing the inner series first and then exponentiating gives **1 modulo 8**. Both sums converge. Why do they disagree, and what changes when we square the answer?

Theorem 1.1 states that for every prime $p$ and every nonzero integer $k$, the number $E(p)^k$ is transcendental over $\mathbb{Q}$. The key step is Theorem 7.2, an integer approximation bound for logarithms of algebraic numbers.

## Reading the paper

Page 2 compares the closest logarithm estimates and describes the use of AI in the proofs, computations and writing. The [literature review (PDF)](LITERATURE-REVIEW.pdf) and its [Markdown source](LITERATURE-REVIEW.md) give the detailed comparison, including the role of the field height and conjugate rank. The search found no earlier proof of the full statement in the sources examined. Priority remains subject to independent review.

| Sections | Question |
| --- | --- |
| 1–3 | How do coefficient calculations differ from evaluation in a complete field? |
| 4–5 | Why do the denominators cancel, and why does taking the $p$th power resolve the discrepancy at 2? |
| 6 | How much can 256 digits establish about a rational approximation? |
| 7–9 | Why do the gaps in $pL(p)$ force transcendence? How does one determinant control all conjugates? |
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
