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
| [QuadraticTwo.quadratic_two_functional_equation](../RamifiedSiegelSeries/FlagQuadraticGunji.lean) | 奇素数レベル・偶二次指標の 3 カスプの大域接続と Gunji の二つの基底での函数等式 |
| [SiegelPoint.classical_quadratic_equation](../RamifiedSiegelSeries/GlobalSiegelClassical.lean) | 古典変数での剰余類和とその函数等式。同ファイルに自明指標の定理もある |

点での値と芽を区別する。Lean の除算は分母が零でも値を返す。除去可能特異点での極限をその値から読むことはできない。`completed₂_germ` は標準因子を掛けた関数との一致を全点の穿孔近傍で述べる。極の完全な分類はこの定理に含まれない。

## 2. 収束域

[全次数の必要十分条件](GlobalConvergence-ja.md)から、次数 2 の絶対収束域は $\Re s>3/2$ と分かる。`domain_two_eq` は一般の `domain 2` と `domain₂` の一致を示す。次数 2 には、二次関係から十分性を直接導く別証明 `degree_two_absolute` もある。まず順序付き Plücker 座標から五つの小行列式 $(A,B,C,D,E)$ を取る。等方性により六番目が $-B$ と分かり、Plücker 関係は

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

## 7. 奇素数レベルの分岐二次指標

$\omega$ は $\mathbf Q_p^\times$ 上の指標で、単数上の制限が非自明な二次指標 $\chi$ を法 $p$ で引き戻したものとする。$p$ の値を指定しなくても、整数代表上の重みは同じである。これを [quadratic_lift](../RamifiedSiegelSeries/FlagGunjiActionBase.lean) で確認する。無限素点の重さは 0 とする。$\omega(-1)=-1$ の場合、[levelSeries_odd](../RamifiedSiegelSeries/GlobalFlagPrime.lean) により向きが逆の二項が打ち消し合い、全ての正の次数で級数は零になる。以下は $\omega(-1)=1$、すなわち $p\equiv1\bmod 4$ の場合である。

### 7.1 三つのカスプを四つの旗に分ける

平面の基底を下二行 $(C,D)$ とし、その中の原始直線を $\ell$ とする。$i=\operatorname{rank}_{\mathbf F_p} C$ がカスプの番号である。直線の最初の二座標を $c_\ell$ とし、$c_\ell=0\bmod p$ のときに限り `vertical` と書く。次の四通りで尽きる。

| 記号 | $i$ | `vertical` | 直線を固定したときの重み |
| --- | --- | --- | --- |
| $u$ | 2 | 偽 | $w_\ell\chi(t_0)$ |
| $h$ | 1 | 偽 | $w_\ell\,\mathbf 1_{t_0=0\bmod p}\chi(t_1)$ |
| $k$ | 1 | 真 | $w_\ell\chi(t_0)$ |
| $v$ | 0 | 真 | $w_\ell\,\mathbf 1_{t_0=0\bmod p}\chi(t_1)$ |

ここで $t$ は $\ell^\perp/\ell$ の原始整数対に、直線ごとの $\mathrm{SL}_2(\mathbf Z)$ 基底変換を施した座標である。$\chi(0)=0$ とする。[side_split](../RamifiedSiegelSeries/FlagArithmetic.lean) は実際の標準切断からこの表を導く。同一直線上の二つの式の $w_\ell$ は共通である。証明の要点は [隣り合う小行列式の係数の行列式](../RamifiedSiegelSeries/FlagArithmeticIncidence.lean) が符号を除いて非零な座標の平方になることにある。平面を固定したときには [plane_split](../RamifiedSiegelSeries/FlagArithmeticPlane.lean) により、階数 1 の二つの場合を、平面内の原始対の第一座標が法 $p$ で消えるかどうかで判別できる。

### 7.2 二変数格子の Fourier 変換と二つの反射

[FlagBinary](../RamifiedSiegelSeries/FlagBinary.lean) で直線上の二つの完成和を $A(b),B(b)$ とする。$B(b)$ には格子の伸縮を戻す $p^{-b}$ を含める。原始対を取り出すと共通因子は $\pi^{-b}\Gamma(b)L(\chi,2b)$ である。有限 Fourier 変換と Poisson 和公式は

$$
 G A(1-b)=p^{2b} B(b),\qquad G^2=p,\qquad
 G=\sum_{t\bmod p}\chi(t)e^{2\pi it/p}
$$

を与える。[一様評価](../RamifiedSiegelSeries/FlagBinaryStrip.lean) により、$1-m\le\Re b\le m$ の帯で二つの絶対値を、格子の形に依存しない定数と通常の完成 Epstein 和の $m$ での値の積で抑えられる。これを [外側の和](../RamifiedSiegelSeries/FlagSums.lean) に適用して第 3 節と同じ管状領域での正則性を得る。

平面側で $h+k$ に加えて、第一座標を $p$ の倍数に制限した指数 $p$ の部分格子の和を使う。原始座標の第一成分が $p$ の倍数でなくても、ベクトル全体を $p$ 倍したものはこの格子に入る。その寄与が $p^{-2a}$ である。格子を再び共体積 1 にすれば、共通因子を除いた二つの和は

$$
 P=h+k,\qquad D=p^{-a}h+p^a k
$$

となる。[exchange_cells](../RamifiedSiegelSeries/FlagQuadraticOverlap.lean) は両順序での和の一致を、完成因子と極を払う因子を含めて示す。

第 4 節と同じ $x=a+b-1,\ y=b-\tfrac12$ とし、$u_0=x-y,\ v_0=x+y$ と置く。$\delta(t)=p^{-t}-p^{1+t}$ とする。反射を整理する鍵は

$$
 \sqrt p(1+p)D-p(p^{u_0}+p^{-u_0})P
 =\delta(u_0)(h-pk).
$$

左辺は完成後の $a\mapsto1-a$ に対する対称性が読み取れる。[middle_eq](../RamifiedSiegelSeries/FlagQuadraticFactors.lean) のこの計算では $\delta$ による除算が要らない。四成分を次の二組に並べる。

$$
 \bigl(G(h+k),\,u+pv\bigr),\qquad
 \bigl(G\delta(u_0)(h-pk),\,\delta(v_0)(u-p^2v)\bigr).
$$

初期領域で上の文字を原始旗の重み付き和と読んだとき、各組の共通因子は、向きに由来する $1/2$ を含めて

$$
 \tfrac12 p^{x+y} Z(x-y)Z(x+y)W(x)W(y),\qquad
 W(t)=\Lambda(\chi,1+2t)
$$

となる。$\Lambda(\chi,z)=\pi^{-z/2}\Gamma(z/2)L(\chi,z)$ は導手の冪を含まない Mathlib の `completedLFunction` とする。[平面表示と直線表示](../RamifiedSiegelSeries/FlagQuadraticCharts.lean) で、交換 $x\leftrightarrow y$ は各成分を保ち、$y\mapsto-y$ は各組の二成分を交換する。従って $(x,y)\mapsto(-y,-x)$ は各成分を保つ。[二成分の貼り合わせ](../RamifiedSiegelSeries/FlagTwin.lean) と [積分による延長](../RamifiedSiegelSeries/FlagTwinExtension.lean) を経て、この対称性が全域で成立する。

### 7.3 留数と三成分の復元

$r=3/2-s,\ t=2s-3/2$ とし、

$$
 N(s)=p^t W(s-1)W(s-\tfrac12)Z(t)
$$

と書く。元の標準切断による級数を $E_i=E_i(g,s)$ とする。[留数の計算](../RamifiedSiegelSeries/FlagQuadraticResidue.lean) は、次の三式がそれぞれ $s\leftrightarrow r$ で不変な整関数に延長されることを示す。

$$
 M=N E_1,\qquad P_+=N(E_2+p E_0),\qquad
 P_-=N\delta(t)(E_2-p^2 E_0).
$$

最初の式では $G$ を除いた。$\Re s>3/2$ で $N(s)\delta(t)\ne0$ を証明し、$E_0=(P_+-P_-/\delta(t))/((p+p^2)N)$、$E_2=(pP_++P_-/\delta(t))/((1+p)N)$ と復元する。[continued_hasSum](../RamifiedSiegelSeries/FlagQuadraticContinuation.lean) は各成分について、元の剰余類和がこの値に収束することを示す。

### 7.4 Gauss 和の符号と標準完成

$G^2=p$ だけでは標準完成に移るときの符号が残る。$p=4j+1$ とし、$T\to+\infty$ で

$$
 \frac{\theta(2/p+i/(p^2T))}{\sqrt T}
$$

を二通りに評価する。[剰余類に分けた和](../RamifiedSiegelSeries/FlagQuadraticGaussLimit.lean) の極限は $G$ である。一方、[テータ函数の反転と偶数平行移動](../RamifiedSiegelSeries/FlagQuadraticCusp.lean) で引数を $2j/p+iT$ に移す。[各平方根の主値の極限](../RamifiedSiegelSeries/FlagQuadraticGaussSign.lean) から $G=+\sqrt p$ となる。この符号と原始 Dirichlet $L$ 函数の函数等式により

$$
 N(s)=\bigl[p^{s-3/2}W(s-1)d(t)\bigr]\,D_\chi(s),\qquad
 D_\chi(s)=p^s\Lambda(\chi,2s)\xi(4s-2)
$$

の角括弧内が反射で不変になる。因子の積の等式は芽として使う。[standard_cross](../RamifiedSiegelSeries/FlagQuadraticStandard.lean) に符号の仮定はない。

$X=p^{2s},\ Y=p^{2r},\ \epsilon=p^{-1/2}$ とする。$\delta(t)=p^{-3/2}(Y-pX)$ である。[gunji_reversal](../RamifiedSiegelSeries/FlagGunjiMatrix.lean) に三つの不変式を入れ、[quadratic_two_functional_equation](../RamifiedSiegelSeries/FlagQuadraticGunji.lean) は全ての点の穿孔近傍で

$$
 \begin{aligned}
 V(s)&=D_\chi(s)\mathbf E_p(s),&
 V(r)&=\mathcal R(p,X,Y,1,\epsilon)V(s),\\
 C_i(s)&=\gamma_i(p,X,\epsilon)(B(p,X,1)V(s))_i,&
 C_i(r)&=C_{2-i}(s)
 \end{aligned}
$$

を与える。$\mathcal R$ は既存の `Gunji.reflection` である。同じ固有成分には $X U(p) C_i=X^i p^{-i(i+1)/2}C_i$ が成り立つ。ここでの $U(p)$ は実群上の対称行列による平均である。

## 8. 古典的な上半空間、二重剰余類と一意性

[SiegelPoint](../RamifiedSiegelSeries/GlobalSiegelPoint.lean) は任意次数の $Z=X_0+iY_0$ を、実対称行列 $X_0$ と正定値実行列 $Y_0$ で与える。$T=\sqrt{Y_0}$ を使い

$$
 g_Z=\begin{pmatrix} T & X_0 T^{-1}\\0&T^{-1}\end{pmatrix}
$$

とする。[実群からの射影](../RamifiedSiegelSeries/GlobalSiegelProject.lean)、[分数線形作用](../RamifiedSiegelSeries/GlobalSiegelAction.lean)、[分母のコサイクルと虚部の変換](../RamifiedSiegelSeries/GlobalSiegelCocycle.lean) を証明した。$\gamma$ の下半分を $(C,D)$ とすると、[classical_term](../RamifiedSiegelSeries/GlobalSiegelDenominator.lean) により各項は

$$
 V(\gamma,g_Z)^{-s}=\frac{(\det Y_0)^s}{|\det(CZ+D)|^{2s}}.
$$

次数 2 の [classical_quadratic_equation と classical_trivial_equation](../RamifiedSiegelSeries/GlobalSiegelClassical.lean) ではこの項に有限素点の重みを掛けた剰余類和から出発する。どちらも元の和の `HasSum`、有理型接続、標準完成後のカスプ行列と固有基底での反射を含む。

[GlobalSiegelHeckeMatrix](../RamifiedSiegelSeries/GlobalSiegelHeckeMatrix.lean) では、任意に選んだ左剰余類代表系 $r$ に対する `GlobalHecke.operator` と Gunji の行列の関係 $X U_r\mathbf E_p=M\mathbf E_p$ を両指標で証明した。収束域で代表の変更を済ませ、有限和を有理型接続する。行列上の関数に拡張する `onDomain` は上半空間の外で零とした。実際の評価点はすべて上半空間に入る。

[leading_two](../RamifiedSiegelSeries/FlagIndependence.lean) は、各カスプの方向へ実対角成分を伸ばして主項を正規化したときの極限を $\delta_{ij}$ と同定する。従って $\Re s>3/2$ で三成分は一次独立である。さらに $s=2$ で評価行列が正則になる三点を固定する。その行列式は恒等的に零ではない有理型関数なので、どの点の穿孔近傍でも三成分を分離できる。[GlobalSiegelUniqueness](../RamifiedSiegelSeries/GlobalSiegelUniqueness.lean) は、全ての古典変数 $Z$ について函数等式を満たす行列の芽が一意であることと、$Z\mapsto-(pZ)^{-1}$ に対する Fricke 変換則を示す。

これらは [Gunji の函数等式](https://arxiv.org/abs/2306.10696) の次数 2・重さ 0 に対応する。次数 3 以上の大域接続、一般の重さ、極の完全な分類はここには含めていない。
