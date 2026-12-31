# 分岐 Siegel 級数の局所函数等式

## 定理を読む入口

[SiegelMeromorphic.lean](../RamifiedSiegelSeries/SiegelMeromorphic.lean) の `siegel_germ_equation` が中心となる定理である。正次数 $n$、奇剰余標数、導手指数 1 の分岐二次指標を扱う。行ベクトル $S(T,s)=(S_0(T,s),\dots,S_n(T,s))$ に対して

$$
\boxed{S(T,-s)\,M(s)=\gamma(T,s)\,S(T,s)}
$$

を有理型函数の恒等式として証明した。任意の複素数 $s_0$ に対し、ある穴あき近傍内のすべての $s$ とすべての列ベクトル $v$ で両辺を $v$ に作用させた値が等しい。行列 $M$ は加法指標と $T$ を選ぶ前に一つ選べる。$\gamma$ は切断を選ぶ前に定まる。

| 確認したい内容 | Lean の入口 |
| --- | --- |
| 奇素数 $p$ ごとの $\mathbf Q_p$ 上の定理 | [PadicModel.siegel_equation](../RamifiedSiegelSeries/PadicEquation.lean) |
| 非退化性だけで極を含む全平面の主張を得る | [siegel_germ_equation](../RamifiedSiegelSeries/SiegelMeromorphic.lean) |
| 級数の変数を $s\mapsto n+1-s$ とした流儀 | [uncentered_functional_equation](../RamifiedSiegelSeries/Uncentered.lean) |
| 積分の絶対収束と、収束域での等式 | [siegel_equation_integral](../RamifiedSiegelSeries/SiegelEquation.lean) |
| 任意の切断に対する作用素の式 | [RamifiedSection.functional_equation](../RamifiedSiegelSeries/SectionEquation.lean) |
| 分母を払った全複素数での等式 | [siegel_functional_equation](../RamifiedSiegelSeries/SiegelEquation.lean) と [PolynomialEquation](../RamifiedSiegelSeries/MatrixLimitEquation.lean) |
| 収束域外の値の一意性 | [siegelSeries_continuation_unique, meromorphic_eq_of_halfplane](../RamifiedSiegelSeries/MatrixLimitUnique.lean) |
| 次数 1 の Gauss 和および行列成分 | [functional_equation_one, intertwiningMatrix_one](../RamifiedSiegelSeries/WeylRankOne.lean) |

これらの名前空間は `RamifiedSiegelSeries.Local` である。末尾の比較問題以外では、前編の超幾何行列の固有値や可換性を仮定しない。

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

## 8　何が超幾何公式と一致したか

$u=z^{-2}=q^{2s}$、$\beta^2=\omega(-1)/q$ とする。

* 任意の次数で $M_{0n}=1$ を長い Weyl 切断から証明した。また $i+j\not\equiv n\pmod2$ のとき $M_{ij}=0$ を単数による相似変換から証明した。いずれも [前編](AllDegrees-ja.md) の行列と一致する。さらに $a\in O^\times$ に対して $S_j(aT,s)=\omega(a)^{n+j}S_j(T,s)$、$\gamma(aT,s)=\omega(a)^n\gamma(T,s)$ が得られる。
* 次数 1 では [WeylRankOne](../RamifiedSiegelSeries/WeylRankOne.lean) が全成分を同定する。$T=(\pi^h b)$、$b\in O^\times$ とし、$\bar\omega$ を剰余体の二次指標の零延長と書くと

$$
 A_b(s)=q^h\chi_s(\pi^{-(h+1)})\sum_{x\in O/\pi O}\bar\omega(x)\psi_1(-bx),\qquad
 S(T,s)=(A_b(s),1),\qquad
 M=\begin{pmatrix}0&1\\ \beta^2&0\end{pmatrix}.
$$

Gauss 和の二乗公式は $A_b(s)A_b(-s)=\beta^2$ を与える。局所係数は $A_b(-s)$ で、全複素数で明示的な等式になる。

**次数 2 以上の一般の非零成分と $\,{}_4\phi_3$ 公式との同定は未証明である。** この比較問題は函数等式の直接証明から分離できる。[IntegralComparison](../RamifiedSiegelSeries/IntegralComparison.lean) では前編の多項式行列 `continuedMatrixPoly` を $H$ とし、

$$
 E_{ij}(z)=z^{2\lfloor n/2\rfloor} H_{ij}(z^{-2})
$$

と置いた。`entryTest_iff` は右半平面で前編の正則条件を満たし $D(z)\ne0$ であるパラメータでの一致を、有限個の多項式恒等式

$$
 P_{ij}E_{0n}=D E_{ij}
$$

と同値にする。これを全次数で解けば、既証の q-Krawtchouk 対角化から各固有列に沿った明示的なスカラー等式が得られる。今回の一般次数の $\gamma$ は行列式積分と有理式で与えている。局所定数や Euler 因子による積表示との照合も別の問題である。

## 9　検証

リポジトリ直下で [README の手順](../README.md#reproduction) に従い `python3 scripts/verify.py` を実行する。モジュールの読込範囲と依存バージョンを照合し、補題を含む全宣言の公理依存を監査する。次に全宣言を根として証明本体と推移的依存をエクスポートし、全ての根の存在と公理集合を検査して `con-leche --verified` で再検証する。Lean の直接依存パッケージは Mathlib のみである。
