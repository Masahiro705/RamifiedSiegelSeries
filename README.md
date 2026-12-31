# RamifiedSiegelSeries

[![Lean](https://github.com/Masahiro705/RamifiedSiegelSeries/actions/workflows/lean.yml/badge.svg)](https://github.com/Masahiro705/RamifiedSiegelSeries/actions/workflows/lean.yml)

A Lean 4 formalization of the local functional equation of ramified Siegel series in arbitrary positive degree and odd residue characteristic. Mathlib is the only direct dependency.

[局所函数等式の証明と規格化](docs/FunctionalEquation-ja.md) · [全次数の行列と有限和](docs/AllDegrees-ja.md) · [偶数ブロック](docs/Proof-ja.md)

## Local functional equation

Fix a DVR $O$ with finite residue field of odd order $q$, uniformizer $\pi$, fraction field $F$, an additive character $\psi$ of conductor zero, and a quadratic character $\omega$ nontrivial on $O^\times$ and trivial on $1+\pi O$. Normalize additive Haar measure by $\operatorname{vol}(\operatorname{Sym}_n(O))=1$. For the labelling of the sections use $f_{j,s}(w_i)=\delta_{ij}$. The lower-right parabolic block carries $\chi_s(x)=\omega(x)|x|^{-s-(n+1)/2}$ on its determinant. For integral $T$ with $\det(T+T^t)\ne0$ let

$$
S_j(T,s)=\int_{\operatorname{Sym}_n(F)} f_{j,s}(w_n n(X))\,\psi(-\operatorname{tr}(TX))\,dX,
\qquad M_{ij}(s)=\int_{\operatorname{Sym}_n(F)} f_{j,s}(w_n n(Y)w_i)\,dY .
$$

The first integral has a unique entire continuation. Each entry of the second has a meromorphic continuation. The main identity is

$$
S(T,-s)M(s)=\gamma(T,s)\,S(T,s).
$$

One matrix works for every $T$ and $\psi$. Both $S_n(T,s)$ and $M_{0n}(s)$ are normalized to one. For $h$ with $(T+T^t)^{-1}\pi^h$ integral the coefficient is given in the absolute half-plane by

$$
\gamma(T,s)=\int_{\det Y\ne0,\;\pi^{h+1}Y^{-1}\text{ integral}}
  \chi_s(\det Y)\,\psi(-\operatorname{tr}(TY^{-1}))\,dY .
$$

The sufficient half-plane proved here is $\Re(s)>(n^2-1)/2$. The full exponent $\sigma=s+(n+1)/2$ reflects as $\sigma\mapsto n+1-\sigma$. The polynomial identity after clearing denominators holds at every complex parameter. The meromorphic statement uses punctured neighborhoods, including at poles.

The following are entry points in `RamifiedSiegelSeries.Local`.

| Theorem | What it proves |
| --- | --- |
| [PadicModel.siegel_equation](RamifiedSiegelSeries/PadicEquation.lean) | Every odd prime and positive degree, with actual p-adic norm, characters and normalized Borel Haar measure |
| [siegel_germ_equation](RamifiedSiegelSeries/SiegelMeromorphic.lean) | A common meromorphic matrix and the scalar equation on arbitrary columns, at every point as germs |
| [siegel_functional_equation, siegel_equation_integral](RamifiedSiegelSeries/SiegelEquation.lean) | Polynomial and integral versions, including absolute integrability |
| [uncentered_functional_equation](RamifiedSiegelSeries/Uncentered.lean) | The full determinant exponent |
| [RamifiedSection.functional_equation](RamifiedSiegelSeries/SectionEquation.lean) | The operator identity for every section satisfying the transformation laws |
| [weylBasis_repr, sectionSpace_finrank](RamifiedSiegelSeries/WeylBasis.lean) | The standard basis of the full level space on the symplectic group |
| [siegelSeries_polynomial](RamifiedSiegelSeries/CenteredEquation.lean), [siegelSeries_continuation_unique](RamifiedSiegelSeries/MatrixLimitUnique.lean) | Degree at most $(h+1)(n-j)$ in $X=q^{-s}$, divisible by $X^{n-j}$, and unique analytic continuation |
| [intertwiningMatrix_formula](RamifiedSiegelSeries/HeckeRational.lean) | A finite formula for every entry from the characteristic polynomial of a Hecke operator |
| [intertwiningMatrix_support](RamifiedSiegelSeries/WeylParity.lean), [intertwiningMatrix_edge](RamifiedSiegelSeries/MatrixLimitEdge.lean) | Parity and corner normalization of the actual integral matrix |
| [intertwiningMatrix_one, functional_equation_one](RamifiedSiegelSeries/WeylRankOne.lean) | Identification with the terminating formula in degree one, and a Gauss-sum equation for all parameters |

The proof of the functional equation uses translated ball cancellation and a finite Hecke recurrence. A separate question is whether the integral matrix equals the specific terminating ${}_4\phi_3$ matrix below in every degree. The comparison is proved in degree one. For $n\ge2$, [entryTest_iff](RamifiedSiegelSeries/IntegralComparison.lean) reduces it to polynomial identities. The general comparison and an explicit product evaluation of the determinant integral remain open here. The general level-one theorem assumes that two is a unit. The separate stabilization results allow dyadic input.

## The finite formulas

* The original four terminating series form a single matrix. After removing the row factors and the overall power of $\beta$, it commutes with the tridiagonal q-Krawtchouk operator. The proof starts from the entries and proves the recurrence by telescoping.
* The full change of basis is invertible for $\beta\ne0$. The matrix admits a polynomial continuation after removal of a common scalar. Point reflection, the last row and the scalar composition formula are proved in all degrees.
* The finite weighted sum stabilizes under explicit conditions on the weights. For the ordinary sum the image-size weight satisfies these conditions. A unique polynomial interpolates all the stabilized hyperbolic representation densities.
* The vector functional equation for compatible weight families is equivalent to finitely many scalar identities at an explicit cutoff.

## Full hypergeometric matrix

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

#check Local.PadicModel.siegel_equation
#check Local.siegel_germ_equation
#check Local.siegel_functional_equation
#check Local.uncentered_functional_equation
#check Local.RamifiedSection.functional_equation
#print axioms Local.siegel_germ_equation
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
