# 分岐 Siegel 級数の局所函数等式

## 定理を読む入口

[SiegelMeromorphic.lean](../RamifiedSiegelSeries/SiegelMeromorphic.lean) の `siegel_germ_equation` が行列版である。全成分を超幾何表示で明示し、各固有列に分解した主定理は [ExplicitEquation.lean](../RamifiedSiegelSeries/ExplicitEquation.lean) の `siegel_scalar_equation` である。正次数 $n$、奇剰余標数、導手指数 1 の分岐二次指標を扱う。行ベクトル $S(T,s)=(S_0(T,s),\dots,S_n(T,s))$ に対して

$$
\boxed{S(T,-s)\,M(s)=\gamma(T,s)\,S(T,s)}
$$

を有理型函数の恒等式として証明した。任意の複素数 $s_0$ に対し、ある穴あき近傍内のすべての $s$ とすべての列ベクトル $v$ で両辺を $v$ に作用させた値が等しい。行列 $M$ は加法指標と $T$ を選ぶ前に一つ選べる。$\gamma$ は切断を選ぶ前に定まる。

| 確認したい内容 | Lean の入口 |
| --- | --- |
| 奇素数 $p$ での超幾何公式と全固有列の函数等式 | [PadicModel.scalar_equation](../RamifiedSiegelSeries/PadicScalar.lean) |
| 絡積分の全成分と対角化 | [intertwiningMatrix_raw, intertwiningMatrix_diagonalization](../RamifiedSiegelSeries/ExplicitEquation.lean) |
| 明示した共通分母による多項式版 | [siegel_explicit_polynomial](../RamifiedSiegelSeries/ExplicitEquation.lean) |
| 局所係数の有限和表示と固有列の比 | [finite_scalar_equation](../RamifiedSiegelSeries/FiniteCoefficient.lean) と [siegel_ratio_equation](../RamifiedSiegelSeries/ScalarRatio.lean) |
| 固有列の式と局所係数の積 | [siegel_scalar_equation](../RamifiedSiegelSeries/ExplicitEquation.lean) と [ScalarEquation](../RamifiedSiegelSeries/FrickeScalar.lean) |
| 奇素数 $p$ ごとの $\mathbf Q_p$ 上の定理 | [PadicModel.siegel_equation](../RamifiedSiegelSeries/PadicEquation.lean) |
| 非退化性だけで極を含む全平面の主張を得る | [siegel_germ_equation](../RamifiedSiegelSeries/SiegelMeromorphic.lean) |
| 級数の変数を $s\mapsto n+1-s$ とした流儀 | [uncentered_functional_equation](../RamifiedSiegelSeries/Uncentered.lean) |
| 積分の絶対収束と、収束域での等式 | [siegel_equation_integral](../RamifiedSiegelSeries/SiegelEquation.lean) |
| 任意の切断に対する作用素の式 | [RamifiedSection.functional_equation](../RamifiedSiegelSeries/SectionEquation.lean) |
| 分母を払った全複素数での等式 | [siegel_functional_equation](../RamifiedSiegelSeries/SiegelEquation.lean) と [PolynomialEquation](../RamifiedSiegelSeries/MatrixLimitEquation.lean) |
| 収束域外の値の一意性 | [siegelSeries_continuation_unique, meromorphic_eq_of_halfplane](../RamifiedSiegelSeries/MatrixLimitUnique.lean) |
| 次数 1 の Gauss 和および行列成分 | [functional_equation_one, intertwiningMatrix_one](../RamifiedSiegelSeries/WeylRankOne.lean) |

これらの名前空間は `RamifiedSiegelSeries.Local` である。第1節から第7節で積分から函数等式を導く。第8節から第11節で前編の超幾何行列と同定し、各固有列の函数等式を得る。

## 1　変数、符号、測度

$O$ を離散付値環、$\pi$ を素元、$F$ を分数体とし、$q=\#(O/\pi O)$ とする。加法指標 $\psi$ は $O$ 上自明、$\pi^{-1}O$ 上非自明とする。$\omega$ は $F^\times$ 上二乗が 1 で、$1+\pi O$ 上自明、$O^\times$ 上非自明とする。$\omega(\pi)$ を一般定理では固定しない。

独立な対称行列成分の添字は `Sym2 (Fin n)` である。対角成分も含む順序なしの対が一度ずつ現れる。格子 $L=\operatorname{Sym}_n(O)$ の体積を 1 とする加法的 Haar 測度を使う。[HaarNormalized.lean](../RamifiedSiegelSeries/HaarNormalized.lean) ではコンパクト開な整数環からこの測度を構成した。一般定理が実際に使うのは加法平行移動不変性、格子の可測性、体積 1、体演算等の可測性である。

$$
n(X)=\begin{pmatrix}1&X\\0&1\end{pmatrix},\qquad
w_n=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
g_X=w_n n(X).
$$

右下の対角ブロック $D$ の行列式にかける指標を

$$
\chi_s(x)=\omega(x)\,|x|^{-s-(n+1)/2},\qquad |\pi|=q^{-1}
$$

と置く。左上のブロック $A$ を使うと $D=A^{-t}$ なので $\omega(\det A)|\det A|^{s+(n+1)/2}$ である。指数全体を $\sigma$ と書く流儀では $s=\sigma-(n+1)/2$ であり、$-s$ は $n+1-\sigma$ に対応する。`PadicModel.centered_eq` はこの定義と Mathlib の通常の $p$ 進絶対値との一致を与える。

$T\in M_n(O)$ には $\det(T+T^t)\ne0$ を課す。$T$ が対称なら、2 が単元のもとでこれは $\det T\ne0$ と同値である。$X$ の対称性から $\sum_{ij}T_{ij}X_{ij}=\operatorname{tr}(TX)$ となることも `pair_trace` で証明した。

## 2　標準切断を実際に構成する

$P$ を Siegel 放物型部分群、$\Gamma_0(\pi)$ を整数シンプレクティック群のうち左下ブロックが $\pi$ の倍数のものとする。$w_t$ は末尾 $t$ 対の座標だけを交換する Weyl 代表である。$f_{t,s}$ は $P w_t\Gamma_0(\pi)$ の外で 0 とし、その上で

$$
 f_{t,s}(p w_t k)=\chi_s(\det D_p)\,\omega(\det D_k)
$$

と定める。[WeylStabilizer](../RamifiedSiegelSeries/WeylStabilizer.lean) と [WeylSection](../RamifiedSiegelSeries/WeylSection.lean) は安定化群上で積が 1 になることから表示の独立性を示す。`standardSection_standard` が存在、`StandardSection.unique` が一意性を与える。

全群を覆うことの証明で鍵になるのは、下段が $(C,D)$ の元を右から下三角単冪元で動かし、$C$ を可逆にする操作である。$C^t v=0$ となる非零 $v$ を取り $w=D^t v$ と置くと、$w\ne0$ かつ $Cw=0$ である。$w_i\ne0$ となる $i$ で

$$
 C'=C+\pi D e_i e_i^t
$$

とすれば、$C'(z-(z_i/w_i)w)=Cz$ から像が広がり、$v^t C'w=\pi w_i^2\ne0$ からその包含は真である。したがって有限回で開胞へ移れる。開胞上では対称消去を行う。非対角成分が最大の分母を持つ場合に、2 が単元であることを用いて同じ分母を持つ対角ピボットを作る。

[WeylIwasawa](../RamifiedSiegelSeries/WeylIwasawa.lean) は二重剰余類の分割と岩澤分解を与える。[WeylBasis](../RamifiedSiegelSeries/WeylBasis.lean) では群上の切断空間に対して `Module.Basis` を構成し、次元が $n+1$、座標が $f(w_t)$ であることを示した。

## 3　安定積分と多項式

各切断について

$$
 W_{T,d}(f)=\int_{\pi^{-d}L} f(g_X)\psi(-\operatorname{tr}(TX))\,dX
$$

とする。右変換則により被積分函数は $L$ 周期である。各剰余類の体積はちょうど 1 なので、$R_d=O/\pi^dO$ とすると

$$
 W_{T,d}(f)=\sum_{A\in\operatorname{Sym}_n(R_d)}
 f(g_{\pi^{-d}\widetilde A})\,\psi_d(-\langle T,A\rangle).
$$

[SectionWeights](../RamifiedSiegelSeries/SectionWeights.lean) で前編の重みの合同不変性・レベル間の両立性を導き、[HaarIntegral](../RamifiedSiegelSeries/HaarIntegral.lean) で剰余類の積分と有限和を同定した。$(T+T^t)B=\pi^h I$ を満たす整数行列 $B$ があれば、$d\ge h+1$ で安定する。非退化な $T$ に対してそのような $h$ は余因子行列から得られる。

$W_T(f)$ を安定値、$S_t(T,s)=W_T(f_{t,s})$ と書く。$z=q^{-s}$ に対し

$$
 S_t(T,s)=S_t^*(z),\qquad z^{n-t}\mid S_t^*(z),\qquad
 \deg S_t^*\le(h+1)(n-t),\qquad S_n^*=1.
$$

開胞での消去に現れる非整ピボットは $n-t$ 個で、各分母指数が 1 以上 $h+1$ 以下であることから上下の次数制約が従う。最後の切断は開胞上で $L$ の指示函数になる。[SeriesPolynomialOrder](../RamifiedSiegelSeries/SeriesPolynomialOrder.lean) と [SeriesPolynomialLast](../RamifiedSiegelSeries/SeriesPolynomialLast.lean) を参照。

## 4　平行移動した球での相殺

この証明で重要なのは、中心 0 の球の積分が安定するという主張を強めることである。$d\ge h+1$ かつ $Z\notin\pi^{-d}L$ なら、平行移動した球 $\pi^{-d}L-Z$ の積分は**その球だけで零**になる。

$Z$ の最小分母指数を $r>d$ とすると、対応する有限和の台は法 $\pi^r$ で $\pi^d A$ の値を指定したファイバーである。このファイバーの指示函数を重みに掛けると、合同不変性に必要な深さは $\max(1,r-d)$ になる。$d\ge h+1$ だから前編の深いレベルの相殺が適用できる。相殺後の和は $\pi$ の倍数の行列だけに台を持つ。一方、指定したファイバーは最小分母の選び方からそこに交わらない。[OffBall.lean](../RamifiedSiegelSeries/OffBall.lean) でこの議論を形式化した。

$Y$ が可逆なら、ブロック行列の積と左変換則から

$$
f(g_Yg_X)=\chi_s(\det Y)\,f(g_{X-Y^{-1}})
$$

となる。そこで $Z=Y^{-1}$ と取る。$Z$ が球内なら通常の変数変換をし、球外なら上の相殺を使う。両方を合わせると

$$
\begin{aligned}
 &\int_{\pi^{-d}L} f(g_Y g_X)\psi(-\operatorname{tr}(TX))\,dX\\
 &\quad=\chi_s(\det Y)\,\mathbf1_{\pi^{-d}L}(Y^{-1})
 \,\psi(-\operatorname{tr}(TY^{-1}))\,W_{T,d}(f).
\end{aligned}
$$

この段階では $Y$ は固定したままである。[SectionProduct](../RamifiedSiegelSeries/SectionProduct.lean)、[TranslatedPeriod](../RamifiedSiegelSeries/TranslatedPeriod.lean)、[IntegralEquation](../RamifiedSiegelSeries/IntegralEquation.lean) の順に追うと、符号と指示函数の出所がわかる。

## 5　積分としての函数等式

標準絡作用素と局所係数を

$$
 (A_s f)(g)=\int_{\operatorname{Sym}_n(F)} f(g_Yg)\,dY,
$$

$$
 \gamma_d(T,s)=
 \int_{\det Y\ne0,\;Y^{-1}\in\pi^{-d}L}
 \chi_s(\det Y)\,\psi(-\operatorname{tr}(TY^{-1}))\,dY
$$

とする。切り取る変数は $Y^{-1}$ である。特異行列の集合は測度零である。実際、スカラー平行移動 $Y+aI$ に沿った行列式は $a$ の非零多項式になり、その零点集合は有限である。[Singular](../RamifiedSiegelSeries/Singular.lean) の証明に使う体上の補助測度は、正次数なら格子上の確率測度の一成分への押し出しから構成できる。[HaarAuxiliary](../RamifiedSiegelSeries/HaarAuxiliary.lean) はこの測度が無原子的であることを示す。

$N=n(n+1)/2$ とする。必要な絶対収束の十分条件として

$$
 |\chi_s(\pi)|>q^N,\qquad\text{すなわち}\qquad
 \Re s>(n^2-1)/2
$$

を証明した。分母指数 $r$ の殻の体積を $q^{rN}$ で上から抑え、切断の値を $|\chi_s(\pi)|^{-r}$ と固定した平行移動に由来する定数との積で抑える。[DeterminantBound](../RamifiedSiegelSeries/DeterminantBound.lean) の余因子行列による評価がここで効く。[StandardConvergence](../RamifiedSiegelSeries/StandardConvergence.lean) と [WeylIntegral](../RamifiedSiegelSeries/WeylIntegral.lean) は有限和に必要な点と行列成分に必要な点の収束を別々に証明している。収束限界の最良性は主張しない。

前節の式を $Y$ について積分する。$X$ 側は有限和に直せるため、交換は有限和と絶対収束積分の交換だけで済む。これにより

$$
 W_T(A_s f)=\gamma_d(T,s) W_T(f)
$$

を得る。長い Weyl 元に対応する $f_{n,s}$ で $W_T(f_{n,s})=1$ だから、$\gamma_d(T,s)$ は十分大きな $d$ に依存しない。[LongGamma.lean](../RamifiedSiegelSeries/LongGamma.lean) ではこの行列式積分自体の可積分性も証明した。

合同変換 $X\mapsto gXg^t$ の体積倍率は $|\det g|^{n+1}$ である。この変数変換を行うと左の指標が $\chi_s(x^{-1})|x|^{-(n+1)}=\chi_{-s}(x)$ に移る。[HaarDeterminant](../RamifiedSiegelSeries/HaarDeterminant.lean) と [HaarDual](../RamifiedSiegelSeries/HaarDual.lean) を参照。したがって $M_{ij}(s)=(A_s f_{j,s})(w_i)$ と置けば

$$
 A_s f_{j,s}=\sum_i M_{ij}(s) f_{i,-s},\qquad
 \sum_i M_{ij}(s) S_i(T,-s)=\gamma(T,s)S_j(T,s).
$$

右半平面で通常の絶対収束積分と同一視しているのは入力側の $S_j(T,s)$ であり、反射側には安定値を使う。

## 6　絡作用素の全成分を有限行列から計算する

この段階で必要なのは $M(s)$ の有理性である。右の主合同部分群 $K(1)$ の不変性を持つ切断に移る。その値は `State`、すなわち $\operatorname{Sp}_{2n}(O)$ の法 $\pi$ での像という有限集合上の値で決まる。剰余体上の群への全射性は不要である。

$a=\operatorname{diag}(\pi I,\pi^{-1}I)$ として

$$
 (Uf)(g)=\chi_s(\pi^{-n})
 \sum_{B\in\operatorname{Sym}_n(O/\pi^2O)}
 f\bigl(g\,n(\pi\widetilde B)\,a\bigr)
$$

を考える。$a$ の共役で上三角単冪の変数に $\pi^2$ が掛かるため、1 回の操作で 2 桁を加える。[HeckeInvariant](../RamifiedSiegelSeries/HeckeInvariant.lean) は剰余類の置換によって $K(1)$ 不変性が保たれることを示す。[HeckeIteration](../RamifiedSiegelSeries/HeckeIteration.lean) はちょうど

$$
 (U^k f)(w_n)=\sum_{B\in\operatorname{Sym}_n(O/\pi^{2k}O)}
 f(g_{\pi^{1-2k}\widetilde B})
$$

を与える。$f(g)=f_{j,s}(gw_i)$ と取ると [HeckeScale](../RamifiedSiegelSeries/HeckeScale.lean) により極限は $q^N M_{ij}(s)$ である。$q^N$ は独立な $N$ 成分を $\pi$ 倍したために生じる。

`State` 上の $U$ の行列を $A(z)$ とする。岩澤分解からその成分は Laurent 多項式で、初期列 $b_{ij}$ は $s$ に依存しない。分母を払って $B(z)=d(z)A(z)$ とし、$B$ の特性多項式を $\mathbf C[z][Y]$ で

$$
 \det(YI-B)=(Y-d)^r Q(Y),\qquad Q(d)\ne0
$$

と分解する。このとき $w_n$ の状態を $\ell$ と書けば

$$
 \boxed{q^N Q(d)\, M_{ij}=(Q(B)b_{ij})_\ell}.
$$

[HeckeRational.lean](../RamifiedSiegelSeries/HeckeRational.lean) の `intertwiningMatrix_formula` がこの有限表示を与える。導出の要点は、$A^k$ 全体の極限がなくても、観測する一成分だけが収束すればよいことである。Cayley–Hamilton により $(A^k Q(B)b_{ij})_\ell$ の $r$ 階差分は零である。収束する列でこの条件を満たすものは定数列になる。初項と極限を等置すれば式が出る。[MatrixLimit.lean](../RamifiedSiegelSeries/MatrixLimit.lean) はこの部分を一般の有限行列について証明する。

## 7　極での扱いと全複素数での等式

$D(z)=q^N Q(d)$ とし、前節の分子を並べた行列を $P(z)$ と置く。$P_{0n}=D\ne0$ である。$a=(h+1)n$ として

$$
 R_i(z)=z^a S_i^*(z^{-1}),\qquad G(z)=\sum_i P_{in}(z)R_i(z)
$$

と置けば、いずれも多項式になる。最後の列を使う理由は $S_n^*=1$ であり、任意の Fourier 係数による除算を避けられることにある。収束半平面の等式から無限個の異なる $z$ で一致することを使い、[MatrixLimitEquation](../RamifiedSiegelSeries/MatrixLimitEquation.lean) で

$$
 \boxed{\sum_i P_{ij}(z)R_i(z)=G(z)S_j^*(z)}
 \quad\text{in }\mathbf C[z]
$$

を証明した。したがって $D(z)=0$ でも分母を払った等式は成立する。一方、$D(z)\ne0$ なら $M=P/D$、$\gamma=G/(z^aD)$ として通常の行列函数等式が成立する。$D$ は最小共通分母とは限らない。各零点が実際の極であることや極における有限値を主張してはいない。

[MatrixLimitMeromorphic](../RamifiedSiegelSeries/MatrixLimitMeromorphic.lean) では Mathlib の `MeromorphicOn` を用いる。孤立点では、収束域内の積分値を残せるように代表元を選ぶ。[SiegelMeromorphic](../RamifiedSiegelSeries/SiegelMeromorphic.lean) ではこれらの代表元の選択に依存しない、穴あき近傍上の一致を結論にする。

## 8　偶奇による消滅と次数 1

$u=z^{-2}=q^{2s}$、$\beta^2=\omega(-1)/q$ とする。

* 任意の次数で $M_{0n}=1$ を長い Weyl 切断から証明した。また $i+j\not\equiv n\pmod2$ のとき $M_{ij}=0$ を単数による相似変換から証明した。いずれも [前編](AllDegrees-ja.md) の行列と一致する。さらに $a\in O^\times$ に対して $S_j(aT,s)=\omega(a)^{n+j}S_j(T,s)$、$\gamma(aT,s)=\omega(a)^n\gamma(T,s)$ が得られる。
* 次数 1 では [WeylRankOne](../RamifiedSiegelSeries/WeylRankOne.lean) が全成分を同定する。$T=(\pi^h b)$、$b\in O^\times$ とし、$\bar\omega$ を剰余体の二次指標の零延長と書くと

$$
 A_b(s)=q^h\chi_s(\pi^{-(h+1)})\sum_{x\in O/\pi O}\bar\omega(x)\psi_1(-bx),\qquad
 S(T,s)=(A_b(s),1),\qquad
 M=\begin{pmatrix}0&1\\ \beta^2&0\end{pmatrix}.
$$

Gauss 和の二乗公式は $A_b(s)A_b(-s)=\beta^2$ を与える。局所係数は $A_b(-s)$ で、全複素数で明示的な等式になる。

## 9　階数 1 の Hecke 作用が三重対角行列を与える

ここからは積分で定義した $M(s)$ と前編の $\,{}_4\phi_3$ 行列の全成分を同定する。第6節の作用素 $U$ は有理性を確保するために用いた。今回は剰余体上で別の Hecke 作用を作り、その行列を求める。

$k=O/\pi O$ とし、$v\in k^n\setminus\{0\}$ と $b\in k$ をとる。整数環への持ち上げにも同じ記号を使い、$v^tw=1$ となる整数ベクトル $w$ を選ぶ。最初の非零成分をピボットにすれば、その場所にだけ値を持つ $w$ を取れる。[Neighbour](../RamifiedSiegelSeries/Neighbour.lean) で定義した行列は

$$
 K(v,w,b)=\begin{pmatrix}
 I+(b-1)wv^t&-ww^t\\
 vv^t&I-vw^t
 \end{pmatrix}.
$$

これはシンプレクティック行列である。$Hf(g)=\sum_{v,b} f(gK(v,w,b))$ と置く。$\Gamma_0(\pi)$ の元の法 $\pi$ での像を $\left(\begin{smallmatrix}a&B\\0&d\end{smallmatrix}\right)$ とすると、総和の添字を

$$
 (v,b)\longmapsto(dv,\ b+(dv)^t Bv)
$$

と取り替えられる。新しい代表を $K'$ としたとき、$K'^{-1}hK$ の左下ブロックは法 $\pi$ で零、右下の行列式は $\det d$ と一致する。後者には $v^t u=0$ なら $\det(I+vu^t)=1$ という事実を使う。[OrbitBlock](../RamifiedSiegelSeries/OrbitBlock.lean) と [Orbit](../RamifiedSiegelSeries/Orbit.lean) により $Hf$ は同じレベル、同じ指標の切断となる。

$c_i=f(w_i)$ と置く。$v$ の最初の非零成分の位置で場合分けする。

* 末尾 $i$ 座標の外に非零成分がある $q^n-q^i$ 個の $v$ については、すべての $b$ が $c_{i+1}$ を与える。
* 末尾 $i$ 座標だけに台を持つ $q^i-1$ 個の $v$ については、$b=0$ が $\omega(-1)c_{i-1}$ を与える。$b\ne0$ は $\bar\omega(b)c_i$ を与えるので、総和で消える。

[Adjacent](../RamifiedSiegelSeries/Adjacent.lean) が個々の値を、[Direction](../RamifiedSiegelSeries/Direction.lean) が個数を、[AdjacentAction](../RamifiedSiegelSeries/AdjacentAction.lean) が総和を扱う。$\varepsilon=\omega(-1)$ と書けば、

$$
 (Hc)_i=\varepsilon(q^i-1)c_{i-1}+q(q^n-q^i)c_{i+1}.
$$

両端では存在しない項の係数が零になる。$\beta^2=\varepsilon/q$ とし、$B_\beta=\operatorname{diag}(\beta^i)$ と置くと、前編の三重対角行列 $J$ に対して $HB_\beta=q\beta B_\beta J$ となる。この平方根の選択はどちらでもよい。

$H$ は右平行移動の有限和で、絡積分は左側の積分だから、各項の可積分性から $HA_s=A_sH$ を得る。$s$ と $-s$ の両方で $H$ の座標行列は同じである。[OrbitIntegral](../RamifiedSiegelSeries/OrbitIntegral.lean) と [IntertwinerComparison](../RamifiedSiegelSeries/IntertwinerComparison.lean) はここから $HM(s)=M(s)H$ を導く。超幾何行列にも、前編の可換性と対角変換により同じ関係が成立する。

## 10　Fricke 変換と一意性

$D_\pi=\operatorname{diag}(\pi I,I)$ とし、

$$
 (\mathcal F f)(g)=f(D_\pi gD_\pi^{-1} w_n)
$$

と置く。この操作はレベルの上下の対角ブロックを交換する。二次指標が逆元で同じ値を取るので、切断空間が保たれる。座標の順を反転すると

$$
 (\mathcal F f)(w_i)=\chi_s(-\pi^{-1})^i f(w_{n-i}).
$$

絡積分で $Y$ を $\pi Y$ に変換することから、$N=n(n+1)/2$ として

$$
 A_s\mathcal F f=q^N\chi_s(\pi^{-1})^n\mathcal F A_s f.
$$

[FrickeOperator](../RamifiedSiegelSeries/FrickeOperator.lean) はこの関係を全成分について証明する。とくに第0行は $z=q^{-s}$ に対して

$$
 M_{0j}(s)=c_j z^{n-j} M_{n,n-j}(s),\qquad
 c_j=\varepsilon^j q^{N-\lfloor(n+1)(n-j)/2\rfloor}.
$$

$n-j$ が奇数なら両辺とも零である。[Fricke](../RamifiedSiegelSeries/Fricke.lean) と [FrickeRaw](../RamifiedSiegelSeries/FrickeRaw.lean) で、積分と超幾何表示の双方からこの式を導く。

ここで前編の多項式行列 `continuedMatrixPoly` を $C$ とし、$m=\lfloor n/2\rfloor$ と置く。

$$
 E_{ij}(z)=z^{2m} C_{ij}(z^{-2}),\qquad d(z)=E_{0n}(z).
$$

$E$ の各成分は次数 $2m$ 以下の多項式で、超幾何行列は一般の $z$ で $E/d$ である。第6節の $P,D$ を使い、差の分母を払って

$$
 R_{ij}=P_{ij}d-D E_{ij}
$$

と置く。$R$ は $H$ と可換、$R_{0n}=0$ で、さらに $R_{0j}=c_j z^{n-j}R_{n,n-j}$ が成り立つ。これらは右半平面の無限個の点で成立するから、多項式の関係式になる。

**第0行と最終行の関係だけで一意性が従う。** $R$ に非零係数があれば、その最小次数を $k$ とする。$j<n$ では $n-j>0$ だから、$R_{0j}$ の第 $k$ 係数は最終行のより低い次数から来る。従って零である。$j=n$ は規格化から零である。第 $k$ 係数行列は $H$ と可換で、第0行が零である。$q(q^n-q^i)\ne0$ が $i<n$ で成り立つので、可換性の第 $i$ 行から第 $i+1$ 行も順に零になる。これは $k$ の取り方に反する。

[FrickeUnique](../RamifiedSiegelSeries/FrickeUnique.lean) は次数についての強帰納法でこの議論を実装し、[EntryIdentity](../RamifiedSiegelSeries/EntryIdentity.lean) で全成分の多項式恒等式を得る。

補助分母 $D$ が消える点も処理する。岩澤分解により、積分の各点で被積分函数のパラメータ依存性は $a b^s$（$b>0$）になる。縦帯内ではその絶対値は両端の絶対値の和で抑えられる。[OrbitContinuity](../RamifiedSiegelSeries/OrbitContinuity.lean) は優収束定理で連続性を示す。[CoreComparison](../RamifiedSiegelSeries/CoreComparison.lean) が $d M=E$ を右半平面の全点に延長し、[SpectralRegular](../RamifiedSiegelSeries/SpectralRegular.lean) が明示公式の分母の非零性を証明する。これで右半平面の全域で $M$ が前編の4つの $\,{}_4\phi_3$ ブロックと一致する。第7節の分母を払った全平面の等式でも $D,P$ を $d,E$ に置き換えられる。

## 11　各固有列のスカラー函数等式

$u=q^{2s}$、$\delta=n\bmod 2$ とする。前編の q-Krawtchouk 行列 $K$ の第 $j$ 列に沿う級数を

$$
 \mathcal S_j(T,s)=\sum_{i=0}^n K_{ij} S_i(T,s)
$$

と定める。$(a;b)_r=\prod_{k=0}^{r-1}(1-ab^k)$ として

$$
 \lambda_0(u)=\beta^n\frac{(q^{-1-\delta}/u;q^{-2})_m}{(q^\delta/u;q^2)_m},
 \qquad
 \lambda_j(u)=\lambda_0(u)u^{-j}
 \frac{(uq^{1-n};q^2)_j}{(q^{1-n}/u;q^2)_j}.
$$

[ExplicitEquation](../RamifiedSiegelSeries/ExplicitEquation.lean) の `siegel_scalar_equation` は [ScalarEquation](../RamifiedSiegelSeries/FrickeScalar.lean) を結論とする。任意の点の十分小さな穴あき近傍で、同時に

$$
 \boxed{\lambda_j(u)\mathcal S_j(T,-s)=\gamma(T,s)\mathcal S_j(T,s)}
 \qquad(0\le j\le n),
$$

$$
 \boxed{\gamma(T,s)\gamma(T,-s)=\lambda_0(u)\lambda_0(u^{-1})}
$$

が成立する。後者は行列の反転公式と $S_n=1$ を組み合わせる。特定の $\mathcal S_j$ が非零であるという仮定は不要である。局所係数とすべての固有値が有理型函数として零でないことも従う。孤立零点を持つ可能性はある。

ここで $\gamma(T,s)$ 自体は、第5節の行列式積分および第7節の最終列から得る有理式で決まる。単独の $\gamma(T,s)$ を標準的な局所定数や Euler 因子の積に分解する計算は含まない。剰余標数 2 についても、前編の有限和安定化と本編の奇剰余標数の函数等式は適用範囲が異なる。

## 12　局所係数の有限和表示と比の函数等式

整数行列 $\pi^h(T+T^t)^{-1}$ が得られる任意の $h$ を使える。第3節の有限和を $W_{T,h+1}$ と書く。[FiniteCoefficient](../RamifiedSiegelSeries/FiniteCoefficient.lean) では

$$
 \Gamma_h(T,s)=\sum_{i=0}^n
 M^{\mathrm{hyp}}_{in}(q^{2s})\,W_{T,h+1}(f_{i,-s})
$$

を定義した。ここで $M^{\mathrm{hyp}}$ は前編の打ち切り級数である。右半平面では第5節の行列式積分と一致する。任意の点の十分小さな穴あき近傍で第11節の各スカラー等式の $\gamma(T,s)$ をこの有限式で置き換えられる。どの固有列の式にも同じ $\Gamma_h$ を使う。

さらに $\mathcal S_j(T,s)$ は $z=q^{-s}$ の次数 $(h+1)n$ 以下の多項式で、定数項が $\beta^n$ である。実際、$i<n$ なら $S_i^*(0)=0$ であり、最後の行では $S_n^*=1$ と $K_{nj}=\beta^n$ になる。$\beta\ne0$ なので各固有列の級数は恒等的に零にはならない。このことを使って [ScalarRatio](../RamifiedSiegelSeries/ScalarRatio.lean) は同じ意味で

$$
 \boxed{\frac{\mathcal S_j(T,s)}{\mathcal S_0(T,s)}
 =u^{-j}\frac{(uq^{1-n};q^2)_j}{(q^{1-n}/u;q^2)_j}
 \frac{\mathcal S_j(T,-s)}{\mathcal S_0(T,-s)}}
$$

を証明する。局所係数を消去したこの式では、添字 $j$ とスペクトル変数だけから倍率が決まる。分母となる級数の非零性は仮定に含めていない。

## 13　検証

リポジトリ直下で [README の手順](../README.md#reproduction) に従い `python3 scripts/verify.py` を実行する。モジュールの読込範囲と依存バージョンを照合し、補題を含む全宣言の公理依存を監査する。次に全宣言を根として証明本体と推移的依存をエクスポートし、全宣言の収録と公理集合を検査して `con-leche --verified` で再検証する。Lean の直接依存パッケージは Mathlib のみである。
