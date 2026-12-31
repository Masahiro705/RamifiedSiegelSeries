# 素数レベルの Hecke 作用、大域級数と種平均

Lean の名前空間は以下すべて `RamifiedSiegelSeries` の下にある。[局所の分割和と次数降下](PartitionGunji-ja.md)で使った行列がどの代表元から出るかを第 1 節で計算し、第 2 節で大域和の有限素点に作用させる。第 3 節の次数 1 では、上半平面上の古典的な作用も直接計算する。

| 対象 | 証明した範囲 |
| --- | --- |
| 二重剰余類と行列 | 整数行列による軌道分解、Fourier 係数への作用、奇素数での二次・自明両指標の誘導表現上の全成分 |
| 大域 Eisenstein 級数 | 全次数の球状成分を用いた構成、明示的な右半平面での収束と正則性、変換則、指定した有限素点での作用 |
| 解析接続と函数等式 | 次数 1 の重さ 0。レベル 1、自明指標のレベル上げ、二次指標の二つのカスプ |
| 種平均 | 二元自己双対・二重偶符号による Construction A の階数 8 と 16。楕円テータ級数と全係数 |
| 再帰係数 | 任意の奇素数、全次数。Hilbert 記号の可解性判定から二次指標の Hasse 表示まで |
| 自明指標 | 任意次数の局所積分、函数等式、密度、混合偶奇の行列と一般位置の固有基底 |

## 1. 二重剰余類から成分を決める

$\Gamma=\Gamma_0^{(n)}(p)\subset\operatorname{Sp}_{2n}(\mathbf Z)$ を左下ブロックが $p$ で割り切れる部分群とし、$\tau(j)=j(j+1)/2$ と書く。[GlobalHecke](../RamifiedSiegelSeries/GlobalHecke.lean) と [GlobalHeckeOrbit](../RamifiedSiegelSeries/GlobalHeckeOrbit.lean) は整数行列で

$$
\Gamma\operatorname{diag}(I,pI)\Gamma
=\coprod_{S\in\operatorname{Sym}_n(\mathbf Z/p\mathbf Z)}
 \Gamma\begin{pmatrix}I&\widetilde S\\0&pI\end{pmatrix}
$$

を証明する。`unique_digit` は代表を決める $S$ の一意性、`card_orbits` は軌道数 $p^{\tau(n)}$ を与える。ここまでは正の合成数レベルも許す。

[GlobalHeckeSlash](../RamifiedSiegelSeries/GlobalHeckeSlash.lean) の `operator_average` は変換則のもとで代表系に依存しないことを示し、

$$
U(p)f(Z)=p^{-\tau(n)}\sum_S f((Z+\widetilde S)/p)
$$

を得る。[GlobalHeckeFourier](../RamifiedSiegelSeries/GlobalHeckeFourier.lean) の `operator_fourier` は各移動点で収束する Fourier 展開を仮定して新しい係数が $c(pT)$ となることを `HasSum` で示す。半整数行列の非対角成分は $2T_{ij}$ で記録する。

### 標準切断の評価

有限素点の右作用では、代表のシンプレクティック随伴を取り、左から $\operatorname{diag}(p^{-1}I,I)$ を掛けて相似比を消す。[GlobalHeckeCusp](../RamifiedSiegelSeries/GlobalHeckeCusp.lean) の `cusp_term` は部分 Weyl 元 $w_j$ での一項を計算する。$i>j$ で零、$i\le j$ では $j$ 次の対称小行列に対する標準切断の値に $X^j$ を掛ける。$X$ は一様化元での誘導指標の値である。小行列の符号反転と余分な座標の多重度は平均を変えない。

表を得る鍵は最初の列による消去である。$W_m(T)$ は合同不変で、対角に一つ $x$ を足すと、$x=0$ で倍率 1、$x\ne0$ で倍率 $\xi(x)Y$ とする。$\xi$ は零で零に延長した指標である。$F_m=\sum_T W_m(T)$ と置くと

$$
F_{m+2}=\left(1+p^{m+1}Y\sum_x\xi(x)\right)F_{m+1}
 + (p^{m+1}-1)p^{m+1}\xi(-1)Y^2F_m.
$$

最初の対角成分が零でも、残りの列が非零なら二次元の双曲平面が取れる。この場合が最後の項を与える。[GlobalHeckePivot](../RamifiedSiegelSeries/GlobalHeckePivot.lean) の `sum_pivot` がこの消去を行う。[GlobalHeckeSection](../RamifiedSiegelSeries/GlobalHeckeSection.lean) の `kernel_pivot` は実際の生成切断が条件を満たすことを証明する。二次指標の重みを二つ掛けると単数部の符号が消える。$\sum_x\xi(x)$ は二次指標で 0、自明指標で $p-1$ となる。

[GlobalHeckeMoment](../RamifiedSiegelSeries/GlobalHeckeMoment.lean) で生成多項式の係数を比較し、[GlobalHeckeMatrix](../RamifiedSiegelSeries/GlobalHeckeMatrix.lean) で標準切断の平均を復元する。$r=\lfloor(j-i)/2\rfloor$ として、$i\le j$ の成分は

$$
\frac{X^i}{p^{\tau(j)}}
\frac{\prod_{\ell=i+1}^j(p^\ell-1)}
     {\prod_{\ell=1}^{r}(p^{2\ell}-1)}
\begin{cases}
0 & \xi\text{ が二次},\ j-i\text{ が奇数},\\
\xi(-1)^r p^{r^2} & \xi\text{ が二次},\ j-i\text{ が偶数},\\
p^{r(r+1)} & \xi\text{ が自明}.
\end{cases}
$$

[GlobalHeckeExpansion](../RamifiedSiegelSeries/GlobalHeckeExpansion.lean) は作用が切断空間を保つことから、全てのシンプレクティック元でこの行列による展開を得る。[GlobalHeckePadic](../RamifiedSiegelSeries/GlobalHeckePadic.lean) は $\mathbf Q_p$ での二つの定理をまとめる。行列の成分公式には固有値の非衝突を仮定しない。固有切断の基底については `Gunji.Simple` または `Gunji.Trivial.Generic` が必要になる。

## 2. 任意次数の実群上の級数

$\gamma\in\operatorname{Sp}_{2n}(\mathbf Z)$ の下 $n$ 行から、順序付きの全ての $n$ 列の選択に対応する行列式を並べた整数ベクトル $v(\gamma)$ を作る。重複する列の行列式は零となる。[GlobalPluckerMinor](../RamifiedSiegelSeries/GlobalPluckerMinor.lean) で
$v(\gamma)=\pm v(\delta)$ と $\gamma\delta^{-1}$ の左下ブロックの消滅とが同値になる。[GlobalPluckerCoset](../RamifiedSiegelSeries/GlobalPluckerCoset.lean) の `signedCosetEquiv` は $n>0$ で各放物型剰余類がちょうど二つの向きを持つことを示す。

$g\in\operatorname{Sp}_{2n}(\mathbf R)$ に対し $L$ を $\gamma g$ の下 $n$ 行として、$V(\gamma,g)=\det(LL^t)$ と置く。順序付き Cauchy–Binet 公式により、実行列のテンソル冪が定める正定値形式で測った $v(\gamma)$ の長さの二乗は $n!V(\gamma,g)$ となる。したがって [GlobalGroup](../RamifiedSiegelSeries/GlobalGroup.lean) の `series_eq_cosets` は

$$
E(g,s)=\sum_{\gamma\in P(\mathbf Z)\backslash\operatorname{Sp}_{2n}(\mathbf Z)}
 V(\gamma,g)^{-s}
$$

を与える。整数シンプレクティック群の左作用と直交シンプレクティック群の右作用で不変である。

[GlobalSpherical](../RamifiedSiegelSeries/GlobalSpherical.lean) では絶対値 1 以下の重みつきで、$\Re s>(2n)^n/2$ の絶対収束、内部の縦帯上一様収束、正則性を証明した。整数座標空間全体で優評価した十分条件であり、収束域を最適化していない。

[GlobalPluckerWeight](../RamifiedSiegelSeries/GlobalPluckerWeight.lean) の重みは $\gamma$ における標準切断の値である。`cusp_left` は $\Gamma_0^{(n)}(p)$ に対する変換則を、[GlobalParity](../RamifiedSiegelSeries/GlobalParity.lean) は向きを反転した寄与を与える。無限素点が球状なので、$\chi(-1)=-1$ では両向きが相殺する。この場合に非零の大域級数を得るには無限素点の重さも変更する必要がある。

[GlobalPrimeLevel](../RamifiedSiegelSeries/GlobalPrimeLevel.lean) の `levelAction_quadratic` と `levelAction_trivial` は収束域で $X=p^{2s}$ として、有限素点の切断に第 1 節の平均を施してから大域和を取った結果が、元の大域級数ベクトルに Gunji 行列を掛けたものに等しいと示す。高次でこの作用を実変数への古典的 slash 作用と同一視する比較は残っている。

## 3. 次数 1 の解析接続

$z=x+iy$、$y>0$、$Q_z(c,d)=|cz+d|^2/y$ とする。全整数対の和では $(0,0)$ の項を 0 とする。完成因子を含む項を

$$
a_z(c,d;s)=\pi^{-s}\Gamma(s) Q_z(c,d)^{-s}
$$

と書く。[GlobalGaussian](../RamifiedSiegelSeries/GlobalGaussian.lean) で格子和の評価を行い、[GlobalPoisson](../RamifiedSiegelSeries/GlobalPoisson.lean) で第二座標を Fourier 変換する。残りの整数と双対変数の交換により、虚軸上に限定せず $\theta_z(1/t)=t\theta_z(t)$ を得る。

[GlobalEisenstein](../RamifiedSiegelSeries/GlobalEisenstein.lean) の `completed_sum` は $\Re s>1$ で $\Lambda_z(s)=\sum a_z(c,d;s)$ を与える。`completed_reflection`、`residue_zero`、`residue_one` はそれぞれ $\Lambda_z(1-s)=\Lambda_z(s)$、$s=0,1$ での留数 $-1,1$ を証明する。`entire` は $s(1-s)\Lambda_z(s)$ を両端で正則に補った関数である。

奇素数 $p$ で $\chi$ を Legendre 記号、$G=\sum_{a\bmod p}\chi(a)\exp(2\pi ia/p)$ とし、二つの和を

$$
A(z,s)=\sum_{c,d}\chi(c)a_z(c,d;s),\qquad
B(z,s)=\sum_{c,d}\chi(d)a_{pz}(c,d;s)
$$

とする。[GlobalPoissonShift](../RamifiedSiegelSeries/GlobalPoissonShift.lean) で $d=pm+a$ と分け、[GlobalGauss](../RamifiedSiegelSeries/GlobalGauss.lean) の有限 Fourier 変換を組み合わせる。$A,B$ の両方について定数項が消えるので Mellin 変換は整関数になる。[GlobalPrimitiveFE](../RamifiedSiegelSeries/GlobalPrimitiveFE.lean) と [GlobalRamifiedAction](../RamifiedSiegelSeries/GlobalRamifiedAction.lean) で

$$
G A(z,1-s)=p^s B(z,s),\qquad
A(-1/(pz),s)=B(z,s),\qquad
U(p)A=p^{s-1}A,\quad U(p)B=p^{-s}B
$$

が全ての $s$ で成り立つ。$\chi(-1)=-1$ では重さ 0 の各和は中心対称性で相殺する。分岐級数が非自明になる例は $p\equiv1\pmod 4$ である。

[GlobalPrimitive](../RamifiedSiegelSeries/GlobalPrimitive.lean) では gcd で整数対を分ける。向きを区別する原始整数対の和へ移るには、無捻りで $\zeta(2s)$、二次指標で $L(2s,\chi)$ を除く。商の函数等式は分母が消えない点で述べ、分母を掛け戻した整関数の等式を全点で使う。`GlobalPrimitiveFE` には原始級数の有理型性も含めた。

[GlobalEllipticGunji](../RamifiedSiegelSeries/GlobalEllipticGunji.lean) の `up_ramifiedVector` はベクトル $(B,A)^t$ に $p^sU(p)$ が $X=p^{2s}$ の Gunji 行列として作用することを示す。`up_analyticVector` は自明指標の同じ規格化を扱う。正則重さ $k$ の `up_holomorphicVector` と `up_thetaVector` では $X=p^k$ である。

## 4. 種平均と全係数

[GlobalThetaCode](../RamifiedSiegelSeries/GlobalThetaCode.lean) の `TypeII k` は長さ $2k$ の二元自己双対・二重偶符号を表す。自己双対性から位数の平方が $2^{2k}$ となることを [GlobalThetaFourier](../RamifiedSiegelSeries/GlobalThetaFourier.lean) の `code_card_sq` でも示す。対応する格子とテータ級数は

$$
L_C=2^{-1/2}\{v\in\mathbf Z^{2k}: v\bmod 2\in C\},\qquad
\Theta_C(z)=\sum_{v\bmod2\in C}\exp(\pi i z\,v^tv/2).
$$

[GlobalThetaLattice](../RamifiedSiegelSeries/GlobalThetaLattice.lean) の `hasSum_codeTheta` は実際の無限和と偶奇二成分の有限積和を結ぶ。平行移動は符号の重みが 4 の倍数であること、反転は二元 Fourier 変換と MacWilliams 恒等式で証明する。正則性・無限遠での極限 1 を証明し、重さ 12 未満のレベル 1 の尖点形式空間が零であることから $k=4,8$ で $\Theta_C=E_k$ が従う。

[GlobalThetaAut](../RamifiedSiegelSeries/GlobalThetaAut.lean) の自己同型群は格子の双線形形式を保つ全単射で定めた。$2e_i$ の像で全体が決まり、像が有限の箱に入るので有限である。[GlobalGenus](../RamifiedSiegelSeries/GlobalGenus.lean) は実数と各 $\mathbf Z_\ell$ 上の張る加群の等長性で種を指定する。奇素数では $2$ が単元なので、判定は $\mathbf Z_2$ に帰着する。`GenusClass C` は同種の Construction A モデルを整数格子の等長性で割ったものである。`genusSeries_eq_E` は

$$
\frac{\sum_{[D]\in\mathrm{GenusClass}(C)}
             |\operatorname{Aut}(L_D)|^{-1}\Theta_D}
     {\sum_{[D]\in\mathrm{GenusClass}(C)}
             |\operatorname{Aut}(L_D)|^{-1}}
=E_k
$$

を証明する。各等長類ごとの一致から平均の一致を導いた。対象の種の全格子がこの符号構成を持つかどうかは仮定にも結論にも含めていない。

[GlobalThetaCount](../RamifiedSiegelSeries/GlobalThetaCount.lean) で $v^tv=4m$ の各殻が有限であることと、$m>0$ の表現数が階数 8 では $240\sigma_3(m)$、階数 16 では $480\sigma_7(m)$ となることを証明する。定数項は 1。具体例は [GlobalThetaExamples](../RamifiedSiegelSeries/GlobalThetaExamples.lean) の `hamming8`、`hamming8Pair`、`d16Code` である。

## 5. Hasse 不変量を用いた再帰係数

$u,v\in\mathbf Z_p^\times$、$\kappa=\chi(-1)$ とする。[HasseHilbert](../RamifiedSiegelSeries/HasseHilbert.lean) は
$$
(p^a u,p^b v)_p=\kappa^{ab}\chi(u)^b\chi(v)^a
$$
と $p^au X^2+p^bv Y^2=Z^2$ の $\mathbf Q_p$ 上の非自明解による定義の一致を証明する。対角成分を $t_i$ とすると、ここで使う積は $i\le j$ の全ての $(t_i,t_j)_p$ を含む。

[HasseCoefficient](../RamifiedSiegelSeries/HasseCoefficient.lean) では三層の和と二通りの閉じた表示を、まず分母を払って比較する。[HasseRecursion](../RamifiedSiegelSeries/HasseRecursion.lean) がこれを局所積分に適用する。[HasseGunji](../RamifiedSiegelSeries/HasseGunji.lean) の `exists_conic_recursion` は各奇素数で指標を一度だけ選び、$\omega(p)=1$、$z=\sqrt p>0$、$\varepsilon^2=\chi(-1)$ を固定する。付加前の付値列 $A$ に対し全ての $A_i\le e$ を許し、等号も含む。最後の付値を $e$ から $e+2$ に変えた差と固有成分の次数降下を、`conicStep` の係数で各点の穿孔近傍上に証明した。

## 6. 自明指標

[TrivialUp](../RamifiedSiegelSeries/TrivialUp.lean) の上二重対角行列 $J_X$ は対角 $X-p^{i+1}$、直上 $-(p^{i+1}-1)$ を持ち、$J_X M_{\mathrm{triv}}(X)=M(X,p^{-1}) J_X$ となる。右辺の $p^{-1}$ は二次指標の行列を定める式への代数的代入である。[TrivialProducts](../RamifiedSiegelSeries/TrivialProducts.lean) に偶奇両方の基底・逆基底の積公式、[TrivialReflection](../RamifiedSiegelSeries/TrivialReflection.lean) に反射の行列恒等式がある。

局所積分については、[TrivialMeromorphic](../RamifiedSiegelSeries/TrivialMeromorphic.lean) の `siegel_functional_equation` が全 Fourier 指数で共通に使える非零多項式 $D$ と行列多項式 $P$ を与える。収束域で絡積分行列に $D$ を掛けると $P$ になり、分母を払った函数等式と有理型函数等式が従う。[TrivialDensity](../RamifiedSiegelSeries/TrivialDensity.lean) では各成分を階数ごとの有限和と同定し、全成分の和を通常の Siegel 多項式の値および非負整数での双曲型表現密度に結ぶ。

## 7. 文献との対応と残る範囲

- [Gunji, On the functional equations of Siegel Eisenstein series of an odd prime level](https://arxiv.org/abs/2306.10696) で用いる変数では $X=p^{2s}$。全次数の行列の導出、次数 1 の解析的反射、一般次数の局所反射を区別する。
- [Gunji, Recursion formulas for the Fourier coefficients of Siegel Eisenstein series of an odd prime level](https://arxiv.org/abs/2504.17245) では $X=p^{s_{\rm G}}$。二次指標の次数降下では Lemma 4.5 の係数と Theorem 4.6 の再帰を結び付けた。
- [Gunji, On the Fourier coefficients of the Siegel Eisenstein series of odd level and the genus theta series](https://doi.org/10.1016/j.jnt.2022.01.004) の一般の奇レベルの種平均との等式は未証明である。

高次の大域解析接続と函数等式、非球状の無限素点成分、一般の奇素数レベルの種平均、自明指標の次数降下の全体系は残る。局所函数等式や行列の反射だけからこれらを結論していない。
