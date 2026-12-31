# RamifiedSiegelSeries

[![Lean](https://github.com/Masahiro705/RamifiedSiegelSeries/actions/workflows/lean.yml/badge.svg)](https://github.com/Masahiro705/RamifiedSiegelSeries/actions/workflows/lean.yml)

A Lean 4 proof of the finite q-Krawtchouk diagonalization of the even intertwining block for ramified Siegel series. [日本語の証明解説](docs/Proof-ja.md)

The input is the explicit terminating hypergeometric formula for the matrix. The project proves the equivalence of two such formulas, the spectral decomposition and the scalar composition identity. The derivation of this matrix from a local integral, the other parity blocks and the analytic functional equation of the Siegel series remain separate problems.

## Main result

Let $q>1$ be real, $n=2N$, $u=q^{2s}$ and $\beta=\beta_0\ne0$. The algebra treats $u$ as an independent complex variable. Write $P_{ij}$ for the terminating series

$$
{}_3\phi_2\left(\begin{matrix}q^j,-q^{n-j},q^{n-i}\\ q^n,0\end{matrix};q^{-1},q^{-1}\right).
$$

The matrix $K_{ij}=\beta^{2i}P_{2i,j}$, $0\le i,j\le N$, is invertible. For the original even indices $2i,2k$, the matrix $M$ has the two equivalent entry formulas in [Intertwiner.lean](RamifiedSiegelSeries/Intertwiner.lean) and [Original.lean](RamifiedSiegelSeries/Original.lean). On the regular locus,

$$
K^{-1}M K=\operatorname{diag}_{0\le j\le N}
\left(
\beta^{2N}u^{-j}
\frac{(1/(uq);q^{-2})_N\,(uq^{1-2N};q^2)_j}
{(1/u;q^2)_N\,(q^{1-2N}/u;q^2)_j}
\right).
$$

The polynomial version in [Operator.lean](RamifiedSiegelSeries/Operator.lean) is valid before specialization and at all removable singularities. In the normalized formula the common scalar can have poles at $u=q^{2r}$, $0\le r<N$. Lean's field division is total. Its assigned value at a zero denominator must not be interpreted as a meromorphic limit. The denominator-free theorem is the correct starting point there.

## Proof map

All declarations below are in the namespace `RamifiedSiegelSeries`.

| Step | Declarations | Source |
| --- | --- | --- |
| Finite series and difference equation, all degrees | `P_eq_threePhiTwo`, `P_diff`, `P_last` | [Krawtchouk](RamifiedSiegelSeries/Krawtchouk.lean) |
| Full spectrum, restriction of the square and folded spectrum | `T_fullCol`, `fullBasis`, `L_square`, `evenCol_reflect`, `evenBasis` | [Spectrum](RamifiedSiegelSeries/Spectrum.lean) |
| Complex bases with arbitrary nonzero row factor | `cFullBasis`, `cEvenBasis` | [ComplexBasis](RamifiedSiegelSeries/ComplexBasis.lean) |
| Telescoping for the two terminating series | `G_comm`, `oldG_comm` | [Kernel](RamifiedSiegelSeries/Kernel.lean), [OldKernel](RamifiedSiegelSeries/OldKernel.lean) |
| Transformation by propagation from row zero | `oldG_eq_G`, `oldNumerator_eq` | [Transformation](RamifiedSiegelSeries/Transformation.lean), [Original](RamifiedSiegelSeries/Original.lean) |
| Reversible weight and self-adjointness | `detailed_balance`, `pairing_L` | [Balance](RamifiedSiegelSeries/Balance.lean) |
| Translation by a factor of $q^2$ and endpoint interpolation | `edge_shift`, `spectral_shift`, `endpoint_evaluation` | [Shift](RamifiedSiegelSeries/Shift.lean), [Product](RamifiedSiegelSeries/Product.lean), [Endpoint](RamifiedSiegelSeries/Endpoint.lean) |
| Commutation, last row, polynomial eigenvectors | `L_commute_A`, `last_row`, `diagonal_polynomial` | [Operator](RamifiedSiegelSeries/Operator.lean) |
| Scalar and reflection in the original column numbering | `cOldScalar_eq`, `cEvenScalar_spectral_fold` | [OldScalar](RamifiedSiegelSeries/OldScalar.lean), [Normalization](RamifiedSiegelSeries/Normalization.lean) |
| Direct finite-sum action for $0\le j\le 2N$ | `fourPhiThree_eigen`, `original_eigen` | [Intertwiner](RamifiedSiegelSeries/Intertwiner.lean), [Original](RamifiedSiegelSeries/Original.lean) |
| Matrix equation and composition at reciprocal parameters | `M_mul_K`, `block_inversion`, `M_inversion` | [Complex](RamifiedSiegelSeries/Complex.lean), [Intertwiner](RamifiedSiegelSeries/Intertwiner.lean) |
| Invertibility and conjugation | `K_isUnit`, `diagonalization`, `diagonalization_poch` | [Diagonalization](RamifiedSiegelSeries/Diagonalization.lean) |

## Reproduction

Lean 4.37.1 and Mathlib [58f6e1ab](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) are pinned. Mathlib is the only direct package dependency. From a fresh checkout with elan, Bash and Python 3 installed, run

```bash
mapfile -t imports < <(awk '/^public import Mathlib\./ {print $3}' RamifiedSiegelSeries/*.lean | sort -u)
lake exe cache get "${imports[@]}"
python3 scripts/verify.py
```

The verification command runs `lake build`, checks revision pins and module coverage, and enumerates every local declaration from the imported Lean environment, including private helper proofs. It writes the transitive axiom report to `.lake/axioms.log`. The allowed set is `propext`, `Classical.choice` and `Quot.sound`. It exports all local roots with the bundled `leanexport`, checks that every root has a body and audits every axiom record in the export. Finally it runs the bundled `con-leche --verified` on the entire exported dependency closure. There is no trusted Mathlib shortcut. Compiling just the project requires only `lake build` once the dependency cache is ready.

```lean
import RamifiedSiegelSeries
open RamifiedSiegelSeries

#check P_diff
#check L_commute_A
#check last_row
#check original_eigen
#check diagonalization_poch
#print axioms diagonalization_poch
```
