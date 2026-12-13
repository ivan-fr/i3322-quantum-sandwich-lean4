# A Pure-Kernel Lean 4 Two-Sided Quantum Sandwich for the I_3322 Bell Inequality

[![CI](https://github.com/ivan-fr/i3322-quantum-sandwich-lean4/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/i3322-quantum-sandwich-lean4/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25068509.svg)](https://doi.org/10.5281/zenodo.25068509)
[![HexagonMath](https://img.shields.io/badge/HexagonMath-2612.01128-purple.svg)](https://hexagonmath.org/2612.01128)
[![Preprint PDF](https://img.shields.io/badge/Preprint-PDF-blue.svg)](paper/main.pdf)

**Author:** Ivan Besevic (Independent Researcher, ORCID [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))  
**Archive & Preprint:** Zenodo [`10.5281/zenodo.25068509`](https://zenodo.org/records/25068509) (Concept DOI [`10.5281/zenodo.25068508`](https://doi.org/10.5281/zenodo.25068508)) | HexagonMath [`hexagon:2612.01128`](https://hexagonmath.org/2612.01128) | [paper/main.pdf](paper/main.pdf)

This repository contains a **zero-Mathlib, zero-`sorry`, zero-`native_decide`, pure-kernel Lean 4.36.0** formal proof and an independent **zero-float Python 3 standard-library verifier** establishing an **exact rational two-sided quantum sandwich** for the Collins–Gisin $I_{3322}$ Bell inequality across ALL finite- and infinite-dimensional commuting-operator Hilbert spaces ($\mathcal{C}_{qc}$):

$$
\frac{2508753845139523}{10^{16}}
\;\le\; \beta_Q(I_{3322})
\;\le\; \beta_{\mathcal{C}_{qc}}(I_{3322})
\;\le\; \frac{2797354013334861887221413922149170556330303}{11150372599265311570767859136324180752990208}
$$

Numerically:

```text
0.2508753845139523  <=  beta_Q(I_3322)  <=  beta_{C_qc}(I_3322)  <=  0.2508753845157764
```

- **Certified width:** $< 1.825 \times 10^{-12}$. Both endpoints have the same first **11 decimal places** under truncation (`0.25087538451`). Their twelfth digits are 3 and 5.
- **Lower bound:** Explicit $d = 501$ real-symmetric bipartite quantum strategy in $\mathbb{Q}^{501} \otimes \mathbb{Q}^{501}$ ($B_x = A_x$, $A_x^T = A_x$, $A_x^2 = I_{501}$) constructed from 250 exact rational Pythagorean $2 \times 2$ reflection blocks and an anti-diagonal palindrome state.
- **Upper bound:** Exact rational Full NPA Level 4 non-commutative sum-of-squares (NC-SOS) identity ($N = 244$, $D_4$ order-8 Wedderburn blocks $[31, 30, 26, 35, 61]$, 4,492 canonical moments, 7,540 reduced words, common scale $2^{145}$, 102 positive primary squares + 3,794 positive 2-term diagonally-dominant squares, identically zero integer residual).
- **Floating-point unsoundness note:** Standard IEEE-754 `f64` primal-dual SDP solvers fail soundly at Full NPA Level 4, returning an invalid dual bound `0.2508749618` that drops $4.2 \times 10^{-7}$ *below* the certified finite-dimensional quantum lower bound. Our proof eliminates floating-point trust completely.
- **Context & related 2026 work:** Finite-dimensional non-attainment and spatial attainment for $I_{3322}$ were recently established by Pauwels (`arXiv:2608.29734`), Krohn-Grimberghe (`arXiv:2609.29693`, isolating the value to width $10^{-55}$ starting `0.2508753845139765...` via a computer-assisted Jacobi-map proof), and Douglas (`arXiv:2609.05555`, proving spatial attainment and $D(\varepsilon) = \Theta(\log(1/\varepsilon))$). No elementary closed form is known; our complementary contribution is a **self-contained, exact rational two-sided sandwich verified end-to-end inside the pure Lean 4.36.0 kernel (zero Mathlib)** directly via an explicit $d = 501$ Pythagorean strategy and a Full NPA Level 4 NC-SOS certificate over $\mathcal{C}_{qc}$.

## Repository Layout

| Path | Description |
| --- | --- |
| `data/i3322_lower_strategy.json` | Exact rational $d = 501$ Pythagorean block-chain quantum strategy witness |
| `data/i3322_upper_nc_sos.json` | Exact rational Full NPA Level 4 NC-SOS upper-bound certificate |
| `data/SHA256SUMS` | SHA-256 cryptographic checksums for all certificate files |
| `python/verify_i3322.py` | Standalone zero-float verifier using strictly the Python 3 standard library |
| `lean/I3322/Algebra.lean` | Non-commutative $*$-algebra, `QuantumState`, `CTrie`, `dot3`, and `mergeAll` |
| `lean/I3322/Soundness.lean` | Universal $\mathcal{C}_{qc}$ NC-SOS soundness proof (`master_cqc_upper_bound`) |
| `lean/I3322/RatQ.lean` | Zero-Mathlib exact rational field `RatQ` implementing `OrderedCommRing` |
| `lean/I3322/FiniteStrategy.lean` | Finite-dimensional quantum strategy bridge (`toQuantumState` + tridiagonal reduction) |
| `lean/I3322/LowerBound.lean` | Pure-kernel $d = 501$ lower bound (`i3322_lower_bound`) |
| `lean/I3322/UpperData.lean` | Full NPA Level 4 basis trie, primary square columns, and identity moment |
| `lean/I3322/UpperShards/Shard00..19.lean` | 20 cell-balanced parallel `decide +kernel` shards (1,482–1,483 cells each) |
| `lean/I3322/UpperBound.lean` | Assembly of all 20 shards (`i3322_cqc_upper_bound`) |
| `lean/I3322/Main.lean` | Combined master sandwich theorem (`i3322_quantum_sandwich`) |
| `lean/CheckAxioms.lean` | Strict `#print axioms` audit on all master theorems |
| `paper/main.tex`, `paper/main.pdf` | Preprint documenting the construction, `f64` failure, and formal proof |

## Quick Verification

### 1. Independent Zero-Float Python 3 Standard-Library Verifier

```bash
python3 python/verify_i3322.py
```

Verifies SHA-256 checksums, explicitly constructs all $501 \times 501$ exact `Fraction` matrices to verify $A_x^T = A_x$, $A_x^2 = I_{501}$, and the full tensor-product Rayleigh quotient, and independently expands all 3,896 NC-SOS squares across all 7,540 reduced words with zero residual.

### 2. Pure-Kernel Lean 4.36.0 Verification (Zero Mathlib)

Requires `elan` / Lean `v4.36.0` (automatically selected via `lean/lean-toolchain`):

```bash
cd lean
lake build I3322 CheckAxioms
lake env lean CheckAxioms.lean
```

Every master theorem (`i3322_lower_bound`, `i3322_cqc_upper_bound`, `i3322_cqc_upper_bound_decimal`, `i3322_sandwich_width`, `i3322_quantum_sandwich`) depends strictly on the standard Lean 4 kernel axioms:

```text
[propext, Classical.choice, Quot.sound]
```

## Acknowledgments

The author acknowledges the use of Google Gemini Neon for assistance with formalization engineering, certificate structuring, and verification workflows.

## Citation & License

See `CITATION.cff` for citation metadata and `LICENSE` (MIT).
