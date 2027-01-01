# RamifiedSiegelSeries

[![Lean](https://github.com/Masahiro705/RamifiedSiegelSeries/actions/workflows/lean.yml/badge.svg)](https://github.com/Masahiro705/RamifiedSiegelSeries/actions/workflows/lean.yml)

A Lean 4 formalization of the local functional equation of ramified Siegel series in arbitrary positive degree and odd residue characteristic. It also proves the global functional equation of the spherical Siegel Eisenstein series in degree two and all three cusp components for both the trivial and even quadratic characters at odd prime level. Mathlib is the only direct dependency.

[大域級数の最適絶対収束域](docs/GlobalConvergence-ja.md) · [次数 2 の大域解析接続と函数等式](docs/GlobalDegreeTwo-ja.md) · [大域級数・Hecke 作用・種平均・Hasse 不変量](docs/GlobalGunji-ja.md) · [分割和・局所密度・Gunji の $U(p)$](docs/PartitionGunji-ja.md) · [有限 Stone–von Neumann 定理と Weil 表現](docs/Weil-ja.md) · [差分公式・次数・圧縮 Fourier 変換](docs/DifferenceFourier-ja.md) · [局所函数等式の証明と規格化](docs/FunctionalEquation-ja.md) · [全次数の行列と有限和](docs/AllDegrees-ja.md) · [偶数ブロック](docs/Proof-ja.md)

## The module of ramified Siegel series

The [module theorem](RamifiedSiegelSeries/ModuleGeneration.lean) characterizes all finite $\mathbb C[T]$-linear combinations of the standard-section tuples indexed by nonsingular integral symmetric matrices. Write $T=q^{-s}$ and $P(T,Y)=\sum_{t=0}^{n}P_t(T)Y^{n-t}$. For a ramified quadratic character in odd residue characteristic, membership is equivalent to

- $T^{n-t}\mid P_t(T)$ for every $t$,
- $\prod_{a=0}^{r-1}(Y^2-\chi(-1)q^{2a+1})\mid P(\pm q^{-r},Y)$ for every positive $r$ with $2r<n$, at both signs.

Over $\mathbb C[T,T^{-1}]$ the second condition suffices. The [integral formulation](RamifiedSiegelSeries/ModuleIntegral.lean) includes every odd prime with character $(p,x)_p$. The [Japanese proof guide](docs/Module-ja.md) describes the normalization, the finite Fourier obstruction, the two difference formulas and generation at the origin.

## Global series and prime-level operators

The [Japanese guide](docs/GlobalGunji-ja.md) specifies the orientations, spectral shifts, character parity and scope of these results.

| Results | Scope |
| --- | --- |
| [Integral double coset](RamifiedSiegelSeries/GlobalHecke.lean), [Fourier coefficients](RamifiedSiegelSeries/GlobalHeckeFourier.lean), [induced action](RamifiedSiegelSeries/GlobalHeckeExpansion.lean) and [eigenbasis](RamifiedSiegelSeries/GlobalHeckePadic.lean) | All degrees. For both characters the local action indexed by the integral representatives is computed on every symplectic element. The eigenbasis uses generic parameters. |
| [Matrix series](RamifiedSiegelSeries/GlobalSharpConvergence.lean), [compact sets](RamifiedSiegelSeries/GlobalSharpCompact.lean), [cusps](RamifiedSiegelSeries/GlobalSharpCusp.lean), [all full-rank pairs](RamifiedSiegelSeries/GlobalSharpAll.lean) | For every $n\ge 1$, the sum of $\lvert\det(CZ+D)\rvert^{-u}$ over coprime symmetric pairs modulo left basis change converges absolutely exactly when $\Re u>n+1$. The same criterion holds for each cusp of a finite-index subgroup and for all full-rank symmetric pairs modulo basis change. |
| [Real-group parabolic sum](RamifiedSiegelSeries/GlobalGroup.lean), [parity](RamifiedSiegelSeries/GlobalParity.lean) and [prime level](RamifiedSiegelSeries/GlobalPrimeLevel.lean) | With $u=2s$, the exact half-plane for the unweighted series is $\Re s>(n+1)/2$ for $n\ge 1$. This domain also gives absolute convergence and holomorphy for fixed weights of norm at most one, automorphy and the action at the distinguished finite place. |
| [Analytic continuation and reflection](RamifiedSiegelSeries/GlobalPrimitiveFE.lean), [classical action](RamifiedSiegelSeries/GlobalEllipticGunji.lean) | Degree one. Untwisted and Legendre-twisted series, primitive rows, Gauss and Dirichlet factors, Fricke transform and Gunji's matrices. |
| [Classical Hecke action](RamifiedSiegelSeries/GlobalCompareHecke.lean), [Fricke](RamifiedSiegelSeries/GlobalCompareFricke.lean) and [trivial Fricke](RamifiedSiegelSeries/GlobalCompareTrivialFricke.lean) | Both characters, all degrees. Saturation of an integral Lagrangian frame identifies the finite-place action with the scaled real average. |
| [Degree two](RamifiedSiegelSeries/GlobalSiegelCompletion.lean) and [proof guide](docs/GlobalDegreeTwo-ja.md) | Absolute convergence for $\Re s>3/2$, meromorphic continuation, uniqueness and reflection $s\mapsto 3/2-s$ with factors $\xi(2s)\xi(4s-2)$. |
| [Prime-level equation](RamifiedSiegelSeries/GlobalPrimeEntire.lean) and [Gunji basis](RamifiedSiegelSeries/GlobalPrimeGunji.lean) | Degree two, odd prime, trivial character. All three parabolic sums, matrix and scalar functional equations, and a denominator-free identity. |
| [Quadratic equation](RamifiedSiegelSeries/FlagQuadraticGunji.lean), [Gauss sign](RamifiedSiegelSeries/FlagQuadraticGaussSign.lean) and [independence](RamifiedSiegelSeries/FlagIndependenceGerm.lean) | Degree two, odd prime, even ramified quadratic character. Three entire combinations, individual meromorphic continuations, Gunji reversal and Hecke eigenvalues. |
| [Siegel upper half space](RamifiedSiegelSeries/GlobalSiegelAction.lean), [classical series](RamifiedSiegelSeries/GlobalSiegelClassical.lean), [Hecke matrices](RamifiedSiegelSeries/GlobalSiegelHeckeMatrix.lean) and [uniqueness](RamifiedSiegelSeries/GlobalSiegelUniqueness.lean) | Fractional action, positive imaginary part and automorphy factor in all degrees. In degree two, both characters, arbitrary integral representatives and uniqueness of the reflection matrix as a germ. |
| [Genus average](RamifiedSiegelSeries/GenusTheta.lean) and [representation counts](RamifiedSiegelSeries/GlobalThetaCount.lean) | Full genera of even unimodular lattices in the standard rational spaces of ranks 8 and 16. Explicit shell counts for binary Construction A. |
| Hasse recursion for the [quadratic](RamifiedSiegelSeries/HasseGunji.lean) and [trivial](RamifiedSiegelSeries/TrivialHasse.lean) characters | Diagonal forms in both dimension parities over every odd prime, using the Hilbert symbol from a p-adic conic. |
| [Trivial-character local equation](RamifiedSiegelSeries/TrivialMeromorphic.lean), [density](RamifiedSiegelSeries/TrivialDensity.lean), [descent](RamifiedSiegelSeries/TrivialOrdinary.lean) and [eigenbasis recursion](RamifiedSiegelSeries/TrivialRecursion.lean) | Arbitrary positive degree, odd residue characteristic. Ties in the largest valuation are allowed. |

The degree-two argument uses the two orders of summation over integral flags. Their common completion extends across the central region by [Cauchy integrals on parabolic disks](RamifiedSiegelSeries/GlobalHartogsExtension.lean). Taking a Levi residue recovers the spherical parabolic sum. At prime level the three real Hecke translates give the change of basis to the individual cusps for the trivial character.

For the nontrivial even quadratic character the rank-one cusp splits into two flag cells. The two binary sums on a fixed line are exchanged by finite Fourier transform and Poisson summation. [Two pairs of charts](RamifiedSiegelSeries/FlagQuadraticCharts.lean) then give three entire combinations on the Levi residue line. Removing the auxiliary factor gives the standard completion $p^s\Lambda(\chi,2s)\xi(4s-2)$, where $\Lambda$ omits the conductor power. The odd character gives zero at archimedean weight zero by the [orientation pairing](RamifiedSiegelSeries/GlobalFlagPrime.lean).

Global continuation in degrees at least three, general archimedean weights, a full classification of poles and the general odd-level genus formula remain open in this project.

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
| [PadicModel.scalar_equation](RamifiedSiegelSeries/PadicScalar.lean) | Explicit entry formula, polynomial identity and all scalar equations over $\mathbf Q_p$ for every odd prime and positive degree |
| [intertwiningMatrix_raw, intertwiningMatrix_diagonalization](RamifiedSiegelSeries/ExplicitEquation.lean) | The actual integral equals the four terminating blocks throughout the sufficient half-plane |
| [siegel_scalar_equation](RamifiedSiegelSeries/ExplicitEquation.lean), [ScalarEquation](RamifiedSiegelSeries/FrickeScalar.lean) | Simultaneous q-Krawtchouk equations and product formula as meromorphic germs |
| [gammaIntegral_eq_finite, finite_scalar_equation](RamifiedSiegelSeries/FiniteCoefficient.lean) | The individual local coefficient as a finite sum at level $h+1$ |
| [krawtchoukSeries_polynomial, siegel_ratio_equation](RamifiedSiegelSeries/ScalarRatio.lean) | Constant coefficient $\beta^n$ in every channel and the equation for the ratio to channel zero |
| [siegel_explicit_polynomial](RamifiedSiegelSeries/ExplicitEquation.lean) | All parameters, with common denominator of degree at most $2\lfloor n/2\rfloor$ in $q^{-s}$ |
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

Translated ball cancellation proves the integral equation. A finite Hecke recurrence gives rationality. The [rank-one Hecke action](RamifiedSiegelSeries/AdjacentAction.lean) is tridiagonal and [commutes with the integral matrix](RamifiedSiegelSeries/IntertwinerComparison.lean). The [Fricke transform](RamifiedSiegelSeries/FrickeOperator.lean) relates opposite entries. After subtraction of the terminating matrix and clearing denominators, the first possible nonzero coefficient has zero initial row by reflection and normalization. Commutation then forces every row to vanish. This [uniqueness argument](RamifiedSiegelSeries/FrickeUnique.lean) identifies all entries without evaluating a separate integral for every pair of indices.

For $\beta^2=\omega(-1)/q$, let $\mathcal S_j(T,s)=(S(T,s)K)_j$ in the q-Krawtchouk basis below. Write $\lambda_j(u)$ for the displayed diagonal entry, with $u=q^{2s}$. The scalar identities are

$$
\lambda_j(u)\mathcal S_j(T,-s)=\gamma(T,s)\mathcal S_j(T,s),
\qquad
\gamma(T,s)\gamma(T,-s)=\lambda_0(u)\lambda_0(u^{-1}).
$$

The individual coefficient $\gamma$ is given by the determinant integral and a rational expression from the last column. A separate factorization of this individual coefficient into standard local constants and Euler factors is outside these results. The level-one equation assumes that two is a unit. The finite stabilization results also allow dyadic input.

## Differences, degree and finite Fourier compression

For $B=\operatorname{diag}(\pi^{a_i}\alpha_i)$ with unit parts $\alpha_i$, write $T=q^{-\sigma}$. The one-step recursion lowers a largest exponent or deletes its coordinate. The initial polynomial is an explicit product for unit input. The exponent of a separate variable $Y$ selects the rank component $S_{n,t}$ via $[Y^{n-t}]$.

For sorted exponents and $0\le t<n$, the same polynomial in $T$ representing $S_{n,t}$ is divisible by $T^{n-t}$ and has degree at most $D=\sum_{i=t}^{n-1}(a_i+1)$. The exact test for vanishing of its coefficient at $D$ depends on the run of exponents equal to $a_t$, a parity count before it, and a product of unit signs. The [Japanese guide](docs/DifferenceFourier-ja.md) gives both cases and explains the indexing.

| Theorem | Result |
| --- | --- |
| [Local.siegel_one_step, Local.siegel_two_step](RamifiedSiegelSeries/ExplicitDifference.lean) | Explicit differences of the continued local integral at fixed full exponent, allowing tied maxima |
| [Local.siegel_unit_product](RamifiedSiegelSeries/UnitProduct.lean), [Local.siegel_recursive](RamifiedSiegelSeries/RankPolynomial.lean) | Initial data and coefficient extraction for arbitrary input order |
| [Local.siegel_degree_classification](RamifiedSiegelSeries/DegreeClassification.lean) | Divisibility, the sharp upper bound and the exact cancellation criterion for the integral |
| [Insertion.two_step](RamifiedSiegelSeries/InsertionDifference.lean), [Insertion.Peak.merge_sum](RamifiedSiegelSeries/MergeSum.lean), [Insertion.Peak.coeff_zero_iff](RamifiedSiegelSeries/InsertionPeakCriterion.lean) | Independent finite partition argument, including merged blocks of any size |
| [ChuVandermonde.chu_vandermonde](RamifiedSiegelSeries/ChuVandermonde.lean), [Pfaff.q_Pfaff_Saalschutz](RamifiedSiegelSeries/PfaffQuotient.lean) | Terminating sums with explicit denominator hypotheses |
| [FiniteFourier.pair_orbit_iff](RamifiedSiegelSeries/WittOrbit.lean), [refined_product](RamifiedSiegelSeries/Valency.lean), [multiplicity_phi32, multiplicity_phi31](RamifiedSiegelSeries/ValencyFormula.lean) | Pair orbits of isotropic subspaces, refined valencies and terminating series for their sums |
| [FiniteFourier.rankLift_iff](RamifiedSiegelSeries/RankOrbits.lean), [compression_spectrum](RamifiedSiegelSeries/FiniteFourierProjector.lean) | Invariant functions on the null cone, characteristic polynomial of the compressed transform and the attained counting norm |
| [FiniteFourier.local_limit](RamifiedSiegelSeries/FourierLimit.lean) | Convergence of the transformed local intertwining integral to $CW$ for arbitrary Witt index $m$ and tuple length $n$ |

The independent one-step calculations now give equality of the **full Sato–Hironaka partition sum** and the local Jacquet integral, coefficient by coefficient. [Local.jacquetPolynomial_coeff](RamifiedSiegelSeries/PartitionCoefficients.lean) sums precisely the configurations of total depth $k$ for each $[T^k]$. [Local.jacquet_partition](RamifiedSiegelSeries/PartitionComparison.lean) covers the actual integral on the absolute half-plane. Simultaneous sorting preserves the pairing of valuations with units. The proof uses the [tail mass](RamifiedSiegelSeries/TailMass.lean), the [all-unit initial value](RamifiedSiegelSeries/PartitionUnit.lean) and an [adjacent exchange at a tied maximum](RamifiedSiegelSeries/PartitionSwap.lean).

For an odd split orthogonal space of dimension $2m+1$, $C$ is the matrix of the normalized negative Fourier transform projected onto the zero Gram locus on both sides, acting on rank functions. The comparison $CW=WH$ holds for rectangular $W$ as well. Here $H$ is the diagonally rescaled transpose of the local limit. The eigenvalues with multiplicities are $(-1)^j q^{-n/2-j(n-j)}$ for $0\le j\le\min(m,n)$. The sharp norm in counting measure is $q^{-n/2}$.

## Representation densities and Gunji's quadratic U(p) matrix

[PadicModel.partition_density_equation](RamifiedSiegelSeries/PadicGunji.lean) fixes characters for an arbitrary odd prime before choosing the degree. It relates all coefficients of the Jacquet polynomial, the partial densities at integral exponents and the completed equation in the triangular eigenbasis. See the [Japanese guide](docs/PartitionGunji-ja.md) for normalization and proofs.

Write $X=q^\sigma$, $Y=q^{n+1}/X$, $u=X^2/q^{n+1}$, $\chi=\omega(-1)$ and $\beta^2=\chi/q$. Let $U_X$ denote Gunji's quadratic cusp matrix with the common weight scalar removed, and let $\mathcal M(u)$ act on columns of section coefficients. The transpose is essential. We prove

$$
 U_Y^t\mathcal M(u)=\frac{q^{n(n+1)/2}}{X^n}\mathcal M(u)U_X^t,
 \qquad \mathcal M(u)^t=\gamma_n(X)C_X R_{Y,X} B_Y.
$$

Here $B_X$ is the triangular eigenbasis with inverse $C_X$. The sole entry of $R_{Y,X}$ in row $i$ is $\gamma_{n-i}(Y)/\gamma_i(X)$ in column $n-i$. Conjugating the transpose of the second formula by the q-Krawtchouk matrix gives the shifted-factorial diagonal. The two triangular bases occur at different parameters.

| Entry point | Statement |
| --- | --- |
| [Local.gunji_density_fourier](RamifiedSiegelSeries/GunjiCount.lean), [Local.gunjiPartial_siegel](RamifiedSiegelSeries/GunjiSpecialization.lean) | Normalized representation counts for $\langle1,\pi\rangle\perp\langle1,-1\rangle^a$ and their partial Fourier sums at $\sigma=a+1$ |
| [Local.gunjiDensity_crt_partition](RamifiedSiegelSeries/GunjiCRT.lean) | A selected factor in a finite Chinese remainder product is the partition generating function |
| [Gunji.diagonalize](RamifiedSiegelSeries/GunjiUpBasis.lean), [Gunji.b_product, Gunji.c_product](RamifiedSiegelSeries/GunjiUpProducts.lean) | Explicit triangular change of basis and inverse under simple auxiliary spectrum |
| [Gunji.spectralD_tridiagonal](RamifiedSiegelSeries/GunjiTridiagonal.lean), [Gunji.raw_transfer](RamifiedSiegelSeries/GunjiReflection.lean) | The auxiliary operator commuting with $U_X$ becomes tridiagonal in the q-Krawtchouk basis, giving the first identity |
| [Gunji.krawtchouk_reflection](RamifiedSiegelSeries/GunjiExplicit.lean), [Local.intertwiningMatrix_gunji_reflection](RamifiedSiegelSeries/GunjiIntegral.lean) | The second identity, including its scalar, for the terminating matrix at generic arguments and the actual integral on its sufficient half-plane |
| [Local.siegel_gunji_equation](RamifiedSiegelSeries/GunjiEquation.lean), [Local.gunji_partition_equation](RamifiedSiegelSeries/GunjiPartition.lean) | Three simultaneous local equations as meromorphic germs and an equation in finite sums alone |
| [PadicModel.congruenceDensity_eventually](RamifiedSiegelSeries/GunjiInteger.lean) | The normalized integer representation count modulo $mp^r$ factors as the count modulo $m$ times the sum of the ramified terms, uniformly in the auxiliary modulus coprime to $p$ and the number of hyperbolic planes |
| [Gunji.polynomial_transfer](RamifiedSiegelSeries/GunjiCollision.lean), [Gunji.raw_transfer_of_domain](RamifiedSiegelSeries/GunjiDenominators.lean) | The transfer holds through eigenvalue collisions, as a polynomial matrix identity after removing the common scalar, and for the terminating matrix wherever its defining denominators are nonzero |
| [Local.characteristic_recursion](RamifiedSiegelSeries/GunjiRecursion.lean), [PadicModel.siegel_by_descent](RamifiedSiegelSeries/GunjiTable.lean) | Quadratic degree descent and recovery of every standard component starting at degree zero |

The proof of degree descent uses the [three levels](RamifiedSiegelSeries/GunjiThreeLevels.lean) $e,e+2,e+4$ of the largest valuation. At the two reflected arguments the zeroth components have constant product and their increments have reciprocal geometric ratios. This determines the scaling under $e\mapsto e+2$. [Reflecting the difference](RamifiedSiegelSeries/GunjiDescent.lean) produces the lower-degree term at $\sigma-1$. The local three-layer sum equals the [Hasse-invariant formula](RamifiedSiegelSeries/HasseRecursion.lean) with the indicated normalization of the Gauss sum.

The [global calculations](#global-series-and-prime-level-operators) build on these local statements. Finite Chinese remainder products and analytic global series have separate definitions.

## Finite Stone–von Neumann theorem and Weil representation

For any finite vector space $V$ over a finite field $K$ of odd characteristic with perfect symmetric pairing, put $W=V^n$. Fix a nontrivial additive character. All names below are in `RamifiedSiegelSeries.FiniteFourier`. The [Japanese proof guide](docs/Weil-ja.md) gives the formulas and conventions.

* [stone_von_neumann_unique](RamifiedSiegelSeries/StoneVonNeumann.lean) identifies any two nonzero irreducible complex representations with this central character. [stone_von_neumann_dimension and stone_von_neumann_weil](RamifiedSiegelSeries/WeilModel.lean) deduce dimension $|W|$ and show that transport of the Weil action to such a model is independent of the chosen isomorphism.
* [fullWeil](RamifiedSiegelSeries/FullSymplectic.lean) acts on functions on $W$ for every symplectic automorphism of $W\oplus W$. Dividing an intertwiner by its [ratio of even to odd determinants](RamifiedSiegelSeries/ParityDet.lean) gives a [multiplicative normalization](RamifiedSiegelSeries/WeilLift.lean). Restricting along the action of $\mathrm{Sp}_{2n}(K)$ on the tuple coordinates gives [weilRepresentation](RamifiedSiegelSeries/WeilRepresentation.lean).
* [weil_existsUnique](RamifiedSiegelSeries/WeilFormulas.lean) proves that the three generator formulas extend to a unique homomorphism on $\mathrm{Sp}_{2n}(K)$. Covariance and the upper unipotent formula already suffice. The action is [unitary](RamifiedSiegelSeries/WeilUnitary.lean). On the split odd rank space, compression of the Weyl action gives $\gamma^{-n}C$.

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

The verification command runs `lake build`, checks revision pins and module coverage, and enumerates every local declaration from the imported Lean environment, including private helper proofs. It rejects unsafe and partial declarations and writes the transitive axiom report to `.lake/axioms.log`. The allowed set is `propext`, `Classical.choice` and `Quot.sound`. It exports all local roots with the bundled `leanexport`, checks the bodies of all definitions and proofs, verifies that every inductive type, constructor and recursor appears in the export, and audits all axiom records. Finally it runs the bundled `con-leche --verified` on the entire exported dependency closure. There is no trusted Mathlib shortcut. Compiling just the project requires only `lake build` once the dependency cache is ready.

```lean
import RamifiedSiegelSeries
open RamifiedSiegelSeries

#check Local.siegel_two_step
#check Local.siegel_recursive
#check Local.siegel_degree_classification
#check Insertion.Peak.merge_sum
#check FiniteFourier.pair_orbit_iff
#check FiniteFourier.local_limit
#check FiniteFourier.compression_spectrum
#print axioms Local.siegel_degree_classification
#print axioms FiniteFourier.local_limit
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
