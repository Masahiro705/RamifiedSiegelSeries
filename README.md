# RamifiedSiegelSeries

[![Lean](https://github.com/Masahiro705/RamifiedSiegelSeries/actions/workflows/lean.yml/badge.svg)](https://github.com/Masahiro705/RamifiedSiegelSeries/actions/workflows/lean.yml)

A Lean 4 formalization of the finite intertwining matrix in every degree, the stabilization of weighted Siegel sums, and the relation between ordinary Siegel polynomials and hyperbolic representation numbers. Mathlib is the only direct dependency.

[全次数の証明と有限和への応用](docs/AllDegrees-ja.md) · [偶数ブロックの独立な証明](docs/Proof-ja.md)

## Results and scope

* The original four terminating series form a single matrix. After removing the row factors and the overall power of $\beta$, it commutes with the tridiagonal q-Krawtchouk operator. The proof starts from the entries and proves the recurrence by telescoping.
* The full change of basis is invertible for $\beta\ne0$. The matrix admits a polynomial continuation after removal of a common scalar. Point reflection, the last row and the scalar composition formula are proved in all degrees.
* The finite weighted sum stabilizes under explicit conditions on the weights. For the ordinary sum the image-size weight satisfies these conditions. A unique polynomial interpolates all the stabilized hyperbolic representation densities.
* The vector functional equation for compatible weight families is equivalent to finitely many scalar identities at an explicit cutoff. Establishing those identities for the actual ramified sections and identifying the finite sums and the matrix with their local integrals remain open in this project.

## Full matrix

Let $q>1$ be real and $u,\beta$ complex. Use the centered variable $u=q^{2s}$ if working with a spectral parameter. For $0\le i,j\le n$ put

$$
K_{ij}=\beta^i\,{}_3\phi_2\left(\begin{matrix}q^j,-q^{n-j},q^{n-i}\\ q^n,0\end{matrix};q^{-1},q^{-1}\right).
$$

The entry formulas are in [RawEdge](RamifiedSiegelSeries/RawEdge.lean), [RawKernel](RamifiedSiegelSeries/RawKernel.lean) and [RawMatrix](RamifiedSiegelSeries/RawMatrix.lean). The matrix vanishes when $i+j\not\equiv n\pmod 2$. For $N=\lfloor n/2\rfloor$ and $\delta=n\bmod 2$, the regular-locus result is

$$
K^{-1}M(u)K=\operatorname{diag}_{0\le j\le n}
\left(
\beta^n \frac{(q^{-1-\delta}/u;q^{-2})_N}{(q^\delta/u;q^2)_N}
u^{-j}\frac{(uq^{1-n};q^2)_j}{(q^{1-n}/u;q^2)_j}
\right).
$$

The statement with these quotients assumes $u\beta\ne0$, $1-uq^{2-n+2k}\ne0$ for $0\le k<n$, and nonzero denominators of the column ratios. The product form removes the last restriction. In odd degree, columns $j$ and $n-j$ have opposite multipliers. At singular parameters use the polynomial core. Lean's total division does not prescribe a meromorphic limit at a pole.

| Theorem | Role |
| --- | --- |
| [raw_regular](RamifiedSiegelSeries/Regularity.lean) | Every denominator used by every admissible term is nonzero on the stated locus |
| [Full.recurrence](RamifiedSiegelSeries/FullRecurrence.lean) | The two parity relations follow from one telescoping certificate |
| [fullBlock_commute, fullEigen, fullM_last](RamifiedSiegelSeries/AllDegrees.lean) | Commutation, eigenvectors and final row |
| [rawMatrix_eq, raw_diagonalization_poch, raw_inversion](RamifiedSiegelSeries/RawMatrix.lean) | Original formulas in all four blocks |
| [continuedCore_diagonalization, continuedCore_inversion](RamifiedSiegelSeries/Continued.lean) | Polynomial entries of degree at most $\lfloor n/2\rfloor$ |
| [continuedMatrixPoly_reflect](RamifiedSiegelSeries/ContinuedReflection.lean) | Point reflection in the polynomial ring |
| [raw_functional_iff, raw_compatibility, raw_reverse](RamifiedSiegelSeries/FunctionalEquation.lean) | Row equations and the normalization for applying them twice |

## Finite sums

For a domain $O$ and a nonzero element $\pi$ write $R_r=O/(\pi^r)$. The polar bound $h$ for the quadratic coefficient matrix $C$ means $(C+C^t)X=\pi^h I$ for some integral matrix $X$. Choose $e$ with $2\mid\pi^e$ or take $e=h$. For compatible primitive characters and weights invariant under congruence by $g\equiv I\bmod\pi^c$, with $W_{r+1}(\pi S)=W_r(S)$, the sum

$$
Z_r=\sum_{S\in\operatorname{Sym}_n(R_r)}
W_r(S)\psi_r\left(-\sum_{i,j}C_{ij}S_{ij}\right)
$$

is constant for $r\ge h+\max(c,1+\min(h,e))$. When $(\pi)$ is maximal with finite residue field of size $q$, write $A_r(a)$ for the number of representations of the quadratic polynomial by $a$ hyperbolic planes. There is a unique polynomial $P$ satisfying

$$
P(q^{-a})=A_r(a)\frac{|R_r|^{n(n+1)/2}}{|R_r|^{2an}}
\quad(a\ge0,\ r\ge d),\qquad d=h+1+\min(h,e).
$$

Its degree is at most $nd$. No invertibility of two is needed.

The following declarations live in the namespace **RamifiedSiegelSeries.Local**.

| Theorem | Role |
| --- | --- |
| [PolarBound.iff_integral_inverse](RamifiedSiegelSeries/PolarBound.lean) | Equivalence with integrality of $\pi^h(C+C^t)^{-1}$ when nonsingular |
| [weightedSum_level, weightedSum_stable](RamifiedSiegelSeries/Truncation.lean) | The one-step and all-level versions |
| [quad_eq_iff_pair](RamifiedSiegelSeries/HyperbolicPlane.lean), [hyperbolic_density](RamifiedSiegelSeries/Hyperbolic.lean) | Quadratic forms, orthogonality and representation counts over finite commutative rings |
| [imageSize_power](RamifiedSiegelSeries/ImagePower.lean), [exists_primitive](RamifiedSiegelSeries/CharacterExistence.lean) | Image cardinalities and existence of primitive characters |
| [independent_character, siegelPolynomial_stable](RamifiedSiegelSeries/StablePolynomial.lean) | Independence of the auxiliary character and level |
| [stable_density_polynomial](RamifiedSiegelSeries/StableDensity.lean) | Existence, uniqueness and a degree bound with only finite residue field assumed for finiteness |
| [finite_criterion](RamifiedSiegelSeries/FiniteEquation.lean) | Equivalence between the vector equation at every sufficiently high level and $n+1$ scalar equations at the cutoff |

## The original even block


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

### Proof map for the even block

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

The verification command runs `lake build`, checks revision pins and module coverage, and enumerates every local declaration from the imported Lean environment, including private helper proofs. It rejects unsafe and partial declarations and writes the transitive axiom report to `.lake/axioms.log`. The allowed set is `propext`, `Classical.choice` and `Quot.sound`. It exports all local roots with the bundled `leanexport`, checks that every root has a body and audits every axiom record in the export. Finally it runs the bundled `con-leche --verified` on the entire exported dependency closure. There is no trusted Mathlib shortcut. Compiling just the project requires only `lake build` once the dependency cache is ready.

```lean
import RamifiedSiegelSeries
open RamifiedSiegelSeries

#check P_diff
#check L_commute_A
#check last_row
#check original_eigen
#check diagonalization_poch
#check raw_diagonalization_poch
#check Local.finite_criterion
#check Local.stable_density_polynomial
#print axioms raw_diagonalization_poch
#print axioms Local.stable_density_polynomial
```
