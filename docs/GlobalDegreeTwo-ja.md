# 次数 2 の大域 Siegel Eisenstein 級数と二つの反射

以下の Lean 宣言は、断らない限り `RamifiedSiegelSeries.Spherical` 以下にある。無限素点は球状、変数は $g\in\operatorname{Sp}_4(\mathbf R)$ と $s\in\mathbf C$ である。$\xi(z)=\pi^{-z/2}\Gamma(z/2)\zeta(z)$ と書く。Lean では $\xi$ に `completedRiemannZeta` を用いる。

## 1. 到達した定理

$P$ を Siegel 放物型部分群とし、$\gamma g$ の下 2 行を $D$、$V(\gamma,g)=\det(DD^t)$ とする。次の二つの等式が結論である。

$$
 E(g,s)=\sum_{\gamma\in P(\mathbf Z)\backslash\operatorname{Sp}_4(\mathbf Z)}
 V(\gamma,g)^{-s}\qquad(\Re s>3/2),
$$

$$
 E^*(g,s)=\xi(2s)\xi(4s-2)E(g,s),\qquad
 E^*(g,3/2-s)=E^*(g,s).
$$

| Lean の宣言 | 保証すること |
| --- | --- |
| [continued₂_hasSum](../RamifiedSiegelSeries/GlobalSiegelCompletion.lean) | 右半平面で無順序和が実際にこの値に収束する |
| [siegel_two_functional_equation](../RamifiedSiegelSeries/GlobalSiegelTwo.lean) | 有理型接続の存在、元の剰余類和との一致、全点の穿孔近傍での標準完成の函数等式 |
| [completed₂_functional_equation](../RamifiedSiegelSeries/GlobalSiegelCompletion.lean) | 完成した級数の `HasSum` と、左右で同じ規則を用いて点値を選んだ有理型関数の全点での反射 |
| [continued₂_unique](../RamifiedSiegelSeries/GlobalSiegelCompletion.lean) | この剰余類和から出発する有理型接続の芽の一意性。同ファイルに左右の変換則もある |
| [PrimeTwo.prime_two_functional_equation](../RamifiedSiegelSeries/GlobalPrimeEntire.lean) | 奇素数レベル・自明指標の 3 つの重み付き剰余類和の有理型接続と行列函数等式 |
| [PrimeTwo.characteristic_germ](../RamifiedSiegelSeries/GlobalPrimeGunji.lean) | 同じ 3 成分を Gunji の固有基底で完成すると反射は $i\leftrightarrow 2-i$ |

点での値と芽を区別する。Lean の除算は分母が零でも値を返す。除去可能特異点での極限をその値から読むことはできない。`completed₂_germ` は標準因子を掛けた関数との一致を全点の穿孔近傍で述べる。極の完全な分類はこの定理に含まれない。

## 2. 収束域

[全次数の評価](GlobalGunji-ja.md)を次数 2 に当てはめると実部が 8 を超える条件を得る。これを改善するため、順序付き Plücker 座標から五つの小行列式 $(A,B,C,D,E)$ を取る。等方性により六番目が $-B$ と分かり、Plücker 関係は

$$AE+B^2+CD=0$$

となる。[GlobalQuadricCoordinates](../RamifiedSiegelSeries/GlobalQuadricCoordinates.lean) はこの座標の単射性も示す。各座標の絶対値が $N$ 以下のとき、$AE\ne0$ なら $B,C,D$ を指定して $AE$ の符号付き約数を数える。$CD\ne0$ の場合も同様で、両方が零なら $B=0$ で各対の一方が零である。[約数関数の評価](../RamifiedSiegelSeries/GlobalDivisorBound.lean) $\tau(m)\le K m^\epsilon$ から [quadric_count](../RamifiedSiegelSeries/GlobalQuadricCount.lean) は個数の上界 $(108K+36)N^{3+2\epsilon}$ を与える。任意の $\Re s>3/2$ で $3+2\epsilon<2\Re s$ とできるので、[二進殻ごとの総和](../RamifiedSiegelSeries/GlobalQuadricSum.lean) が収束する。[GlobalDegreeTwo](../RamifiedSiegelSeries/GlobalDegreeTwo.lean) の正則性は絶対値 1 以下の任意の重みを許す。

## 3. なぜ二つの格子和を使うか

原始的な等方平面 $P$ に原始直線 $\ell\subset P$ を加え、向きを両方に付ける。直線の原始ベクトルの長さの二乗を $L$、平面の共体積の二乗を $V$ とすると、元の旗級数の項は $L^{-a}V^{-b}$ である。向きを数える重複と非原始ベクトルの重複は別々に処理する。

平面を固定すると、直線の和は二変数二次形式 $Q=L/\sqrt V$ の Epstein 級数になる。完成した全整数対の和を $\Lambda_Q(a)$、両端の極を引いた整関数を $\Lambda_{Q,0}(a)$ とする。

$$
 \Lambda_Q(a)=\Lambda_{Q,0}(a)-\frac1a-\frac1{1-a},\qquad
 F_1(a,b)=\frac12\sum_{P\ {\rm oriented}}
 V^{-(b+a/2)}\Lambda_Q(a).
$$

実際の定義は正則部の和と二つの極の項を分離する。[GlobalFlagSeries](../RamifiedSiegelSeries/GlobalFlagSeries.lean) で $\Re a>2,\ \Re b>3/2$ において $2F_1$ が $\xi(2a)$ と向き付き原始旗の和の積に等しいことを証明する。$a\leftrightarrow1-a$ のとき $b+a/2$ を固定すると、反射は $(a,b)\mapsto(1-a,b+a-1/2)$ となる。

ここで各平面についての函数等式を無限和に移すために、[regular_strip](../RamifiedSiegelSeries/GlobalMellinStrip.lean) で

$$
 |\Lambda_{Q,0}(a)|\le2\Re\Lambda_{Q,0}(m)
 \quad (1-m\le\Re a\le m)
$$

を証明する。正規化前の格子が共通の四次元格子に入るので、右辺に現れる Epstein 和は $V^{m/2}$ と四次元の収束和の積で制御できる。$m>2$ かつ $\Re(b+a/2)>3/2+m/2$ で正則部は局所一様に収束する。$b+a/2=s$ を固定した $a=1,0$ での留数は $E(g,s),-E(g,s)$ である。

今度は直線を固定する。[GlobalFlagsExchange](../RamifiedSiegelSeries/GlobalFlagsExchange.lean) は二通りの旗の添字の間の全単射を、原始性と向きを保って構成する。シンプレクティック直交商 $\ell^\perp/\ell$ に現れる二次形式が $Q'=V/L$ で、行列式が 1 になることは [GlobalLineMetric](../RamifiedSiegelSeries/GlobalLineMetric.lean) と [GlobalLineHeight](../RamifiedSiegelSeries/GlobalLineHeight.lean) の計算による。したがって

$$
 F_2(a,b)=\frac12\sum_{\ell\ {\rm oriented}} L^{-(a+b)}\Lambda_{Q'}(b),\qquad
 \xi(2a)F_2(a,b)=\xi(2b)F_1(a,b).
$$

右の等式は [overlap](../RamifiedSiegelSeries/GlobalLineContinuation.lean) で絶対収束域の和の交換から得る。$m>3/2$、$1-m<\Re b<m$、$\Re(a+b)>2+m$ のとき、直線ごとの正則部の和が収束する。ここで $b\leftrightarrow 1-b$ とすると第二の反射 $(a,b)\mapsto(a+2b-1,1-b)$ を得る。

## 4. Weyl 対称性から全域へ

$$
 x=a+b-1,\qquad y=b-\tfrac12,\qquad
 d(u)=u^2(\tfrac14-u^2),\qquad Z(u)=d(u)\,\xi(1+2u).
$$

$Z$ は極を取り除いた整関数として定義する。二つの反射は $(x,y)\mapsto(y,x)$ と $(x,y)\mapsto(x,-y)$ になる。$u=x-y$、$v=y$ と書くと、[GlobalFlagWeyl](../RamifiedSiegelSeries/GlobalFlagWeyl.lean) で比較する二つの関数は極のない点で

$$
 G_1=d(u)F_1\,Z(y) Z(x) Z(x+y),\qquad
 G_2=d(v)F_2\,Z(x-y) Z(x) Z(x+y)
$$

である。極のある点では、たとえば $d(u)F_1=u^2\cdot a(1-a)F_1$ の右辺を正則部と留数で定義する。$X=\Re x$、$Y=\Re y$ と置けば、各表示が使える範囲は次の通りである。

| 表示 | 正則性を示した領域 | その中で使える反射 |
| --- | --- | --- |
| $G_1$ | $X>1,\ Y>1,\ X+Y>7/2$ | 交換 |
| $G_2$ | $X>5/2,\ X-Y>3/2,\ X+Y>3/2$ | 第二座標の符号反転 |

重なりでは $X-Y>3/2,\ Y>1$ となり、第 3 節の等式で両者は一致する。[GlobalFlagGluing](../RamifiedSiegelSeries/GlobalFlagGluing.lean) はこれらの表示を交換・符号反転で移して、$\max(|X|,|Y|)>10$ の全域で接合する。接合した関数は連続で、任意の整関数対を代入した曲線に沿って正則である。境界をまたぐ点にも同じ表示が使える開近傍があることを個別に確認する。

### 中央の領域を埋める積分

接合した外側の関数を $G_{\rm out}$ と書く。固定した $(x,y)$ について $R>4(|X|+10)^2$ かつ $R>Y+11$ を選び、

$$
 G_R(x,y)=\frac1{2\pi i}\int_{|t|=1}G_{\rm out}(x+Rt,y+Rt^2)\,\frac{dt}{t}
$$

を考える。積分路上で $|\Re(x+Rt)|\le10$ なら $4R(\Re t)^2<1$ となる。$\Re(t^2)=2(\Re t)^2-1$ より $\Re(y+Rt^2)<-10$ であり、必ず外側の定義域に入る。$Y<-20$ なら円板内部も同じ外側の領域に入るので、Cauchy の公式により $G_R=G_{\rm out}$ となる。

$x$ を固定し、二つの半径について $y$ の一変数の一致の定理を適用すると、両者を選べる半平面全体で一致する。そこで局所的に半径を固定でき、各整曲線上で正則な大域関数 $G$ を得る。さらに縦と横の複素直線上で一致の定理を使って、もとの両表示との一致、交換と符号反転の不変性を全域へ移す。この構成で用いた補題は [積分のパラメータ依存性](../RamifiedSiegelSeries/GlobalHartogsIntegral.lean)、[円板の評価](../RamifiedSiegelSeries/GlobalHartogsDisk.lean)、[接続の存在](../RamifiedSiegelSeries/GlobalHartogsExtension.lean)、[反射の伝播](../RamifiedSiegelSeries/GlobalFlagUniqueness.lean) に分かれている。

## 5. 留数から大域函数等式を取り出す

$a=1$ に相当する直線 $(x,y)=(s-\tfrac12,s-1)$ に制限する。$a(1-a)F_1$ の補った値が $-E(g,s)$、$u^2=1/4$ なので

$$
 H(g,s)=-4G(s-\tfrac12,s-1),\qquad
 D(s)=Z(s-1)Z(s-\tfrac12)Z(2s-\tfrac32)
$$

とすると $H(g,s)=D(s)E(g,s)$ をまず $\Re s>5/2$ で得る。一致の定理で $\Re s>3/2$ まで延ばし、この半平面で $D(s)\ne0$ であることを確認する。直線上の反射は $(x,y)\mapsto(-y,-x)$ なので整関数 $H$ は $s\mapsto3/2-s$ で不変である。

[GlobalFlagFactors](../RamifiedSiegelSeries/GlobalFlagFactors.lean) が示すように、$D(s)$ は標準因子 $\xi(2s)\xi(4s-2)$ と

$$
 D_0(s)=d(s-\tfrac12)d(2s-\tfrac32)Z(s-1)
$$

の積である。$D_0$ は反射で不変な整関数である。よって $H/D$ が元の級数の有理型接続、$H/D_0$ が標準完成の有理型接続を与える。

## 6. 奇素数レベル、自明指標

$X=p^{2s}$、$M=M_{\mathrm{triv}}(p,X)$ とし、実群上の正規化した平均を $U$ と書く。元のカスプ成分を並べた列を $\mathbf E_p$ とする。[GlobalPrimeOrbit](../RamifiedSiegelSeries/GlobalPrimeOrbit.lean) の切断の和は 1 で、[GlobalCompareTwo](../RamifiedSiegelSeries/GlobalCompareTwo.lean) によって $XU\mathbf E_p=M\mathbf E_p$ が実群上の級数で成立する。従って

$$
 \begin{pmatrix} E\\ UE\\ U^2 E\end{pmatrix}=A(s)\mathbf E_p(s),\qquad
 A(s)_{kj}=X^{-k}(\mathbf 1^t M^k)_j,\quad k=0,1,2.
$$

[行列式の計算](../RamifiedSiegelSeries/GlobalPrimeMatrix.lean) は
$\det A(s)=(X-1)^2(X^2-p^2)/(p^7 X^2)$ を与える。収束域では非零なので左辺の接続から全 3 成分を復元できる。$r=3/2-s$、$\mathbf E_p^*(s)=\xi(2s)\xi(4s-2)\mathbf E_p(s)$ とすれば、[GlobalPrimeReflection](../RamifiedSiegelSeries/GlobalPrimeReflection.lean) は

$$
 \mathbf E_p^*(r)=A(r)^{-1}A(s)\,\mathbf E_p^*(s)
$$

を芽の等式として証明する。$N(s)=\operatorname{adj}(A(s))(H,UH,U^2H)^t$ とすれば、[GlobalPrimeEntire](../RamifiedSiegelSeries/GlobalPrimeEntire.lean) は $\det A(s)\,N(r)=\operatorname{adj}(A(r))A(s)N(s)$ を特異点も含む全点で与える。$N$ の各成分は整関数である。

[GlobalPrimeGunji](../RamifiedSiegelSeries/GlobalPrimeGunji.lean) では $A(r)^{-1}A(s)$ を既存の `Gunji.Trivial.reflection` と照合した。固有基底 $B$ と規格化因子 $\gamma_i$ で $C_i(s)=\gamma_i(X)(B(X)\mathbf E_p^*(s))_i$ とすると、各点の穿孔近傍で

$$
 C_i(r)=C_{2-i}(s),\qquad XUC_i(s)=X^i p^{-i(i+1)/2}C_i(s),\qquad
 \sum_i C_i(s)=E^*(g,s).
$$

## 7. 分岐二次指標に対して使える範囲

[GlobalFlagPrime](../RamifiedSiegelSeries/GlobalFlagPrime.lean) では、平面に標準切断の重みを付けたまま第 3 節の第一の反射まで証明している。留数は重み付きの素数レベル級数になる。非自明な二次指標では、直線を先に固定したときに残る二変数格子の重みに応じて、第二の反射で有限 Fourier 変換が必要になる。今回の球状級数の第二の反射と、自明指標に対する $U$ の 3 本の列による復元だけでは、この場合の大域接続は得られない。$\omega(-1)=-1$ の場合は、球状の無限素点と組み合わせた級数が正の全次数で零になる。
