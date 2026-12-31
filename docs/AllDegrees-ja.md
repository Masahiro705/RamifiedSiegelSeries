# 全次数の絡作用素と有限 Siegel 和

前編の[偶数ブロックの証明](Proof-ja.md)では、三重対角作用素 $T$ の平方を制限した。今回は全行列を扱う。列を右から数えると、偶奇による4通りの式は同じ核にまとまり、$T$ 自身との可換性を直接証明できる。

有限和については別に、深いレベルの相殺と、双曲平面による表現数との同定を示す。両者を結ぶ [finite_criterion](../RamifiedSiegelSeries/FiniteEquation.lean) は、指定した重み族に関する行列函数等式の必要十分条件を与える。局所積分に対する函数等式の直接証明と、この有限行列との対応については[続編](FunctionalEquation-ja.md)を参照。

## 1　行と、右からの列番号

$q>1$ は実数、$u,\beta$ は複素数とする。$Q=q^n$、$t=uq/Q$、$b=q^{-2}$、$(a;b)_k=\prod_{\ell=0}^{k-1}(1-ab^\ell)$ と置く。原式では

$$
n=2N+e+d,\qquad i=2I+e,\qquad j=2J+d,\qquad e,d\in\{0,1\}.
$$

| 次数 | 行 | 列 | $N$ |
| --- | --- | --- | --- |
| 偶 | 偶 | 偶 | $n/2$ |
| 偶 | 奇 | 奇 | $n/2-1$ |
| 奇 | 偶 | 奇 | $(n-1)/2$ |
| 奇 | 奇 | 偶 | $(n-1)/2$ |

それぞれの行列は $(N+1)$ 次正方行列である。$n=0$ では第1行の場合だけが現れる。表以外の成分を零と定義する。各ブロックで変化する前置係数を [rawPrefactor](../RamifiedSiegelSeries/RawEdge.lean)、打ち切り和を [rawSeries](../RamifiedSiegelSeries/RawKernel.lean) とした。

ここで $r=n-j=2R+e$ と置くと $R=N-J$ である。和の上側のパラメータは $uq^{n+1}, Q/(uq),q^{2I},q^{2R}$ であり、下側には $q^{n-e},q^{n-1-e},q^{2(I+R+e)-1}$ が現れる。このうち最初の2因子は

$$
(q^{n-e},q^{n-1-e};b)_k
=\frac{(Q/q;b)_k(Q;b)_{k+e}}{(1-Q)^e}.
$$

この式は Lean では分母を払って用いる。残る前置係数には

$$
w_r=\prod_{a=0}^{r-1}\frac{Q/q^a-1}{Q-Q/q^{a+1}},\qquad
H_m=\frac{(q;q^2)_m}{(qt;q^2)_m}
$$

が現れる。$I$ を一つ増やすと前置係数の比は、$m=I+R+e$ として $t(1-q^{2m+1})/(1-qtq^{2m})$ になる。$I=0$ は $e=0$ と $e=1$ に分け、後者を次数 $n-1$、変数 $uq$ に帰着する。[rawPrefactor_eq](../RamifiedSiegelSeries/RawPrefactor.lean) がこの計算を行う。

結果を $M_{ij}=\beta^{n+i-j}w_r D(i,r)$ と書くと、$i$ と $r$ が同じ偶奇の場合に

$$
D(i,r)=t^I(1-tQ)^e\sum_{k=0}^{\min(I,R)} V_{I,R,e}(k),
$$

$$
V_{I,R,e}(k)=
\frac{b^k(tQ^2,1/t,q^{2I},q^{2R};b)_k H_{I+R+e}}
     {(b,Q/q,q^{2(I+R+e)-1};b)_k(Q;b)_{k+e}}.
$$

$V$ は $I,R$ について対称である。変換を正当化する条件は $u\ne0$ および $1-qtq^{2k}\ne0$（$0\le k<n$）。[raw_regular](../RamifiedSiegelSeries/Regularity.lean) は元の式で実際に使う全分母の非零性を証明する。[rawMatrix_eq](../RamifiedSiegelSeries/RawMatrix.lean) は元の式と右から数えた式の全成分の一致である。

## 2　一つの相殺式で二つの漸化式を得る

重み $w_r$ の隣接比を使うと、$T$ との可換性の成分式は

$$
(q^i-1)D(i-1,r)+(Q-q^i)D(i+1,r)
=(Q/q^r-1)D(i,r+1)+(Q-Q/q^r)D(i,r-1).
$$

$i,r$ が同じ偶奇なら両辺とも零である。異なる場合、$x=q^{2I}$、$y=q^{2R}$、$z=b^k$ と置く。$i=2I,r=2R+1$ と $i=2R+1,r=2I$ の二式に対し、次の量が共通に使える。

$$
F_k=\frac{(1-qQz)(1-z)}{z(1-q^2y)}V_{I,R+1,0}(k).
$$

第1式の左辺から右辺を引いたものの第 $k$ 項は $t^I(F_{k+1}-F_k)$、第2式では $-qty\,t^R(F_{k+1}-F_k)$ となる。代数計算を [combine](../RamifiedSiegelSeries/FullAlgebra.lean)、隣接項の比較を [FullContiguous](../RamifiedSiegelSeries/FullContiguous.lean) と [FullCertificate](../RamifiedSiegelSeries/FullCertificate.lean) に分けた。とくに

$$
(1-q^2yz)V_{I,R+1,0}(k)
=(1-q^2y)(1-Qz)V_{I,R,1}(k)
$$

をそのまま使う。$2k=n$ の境界で $1-Qz$ を割る操作は許されない。実装では項を零で延長し、$F_0=F_{n+1}=0$ から和を消す。

$0\le i<n$ の漸化式だけで十分な理由も証明する。$D_0=1$ とし、第0行が第 $i$ 座標を取り出す作用素多項式を

$$
D_{i+1}=\frac{D_i T-(q^i-1)D_{i-1}}{Q-q^i}
$$

で作る。初回は $D_{-1}$ の係数が零である。第0行を $\ell$ とした行列の第 $i$ 行は $\ell D_i$ に限られる。さらにこの行列全体は $\sum_i\ell(e_i)D_i$ と等しいので $T$ と可換である。これで最終行でも可換性が保証される。[FullWalk](../RamifiedSiegelSeries/FullWalk.lean) の証明は固有値公式に依存しない。

## 3　奇数次数の符号と最終行

前編の列を $P_{\bullet j}$ とし、$\theta_j=q^{n-j}-q^j$ とする。固有列の初期値は $P_{0j}\ne0$、$P_{1j}=\theta_j P_{0j}/(Q-1)$ である（後者は $n>0$）。偶数次数の第0行では共通因子を外した初期点が $u=1$ だった。奇数次数 $n=2N+1$ の初期点は $u=q$ であり、ここで第1座標を取り出す。

奇数次数の共通因子を外した第0行の固有列に対する倍率 $E_j$ は

$$
(1-q^2u)(1-u/q^{2N}) E_j(q^2u)
=\left((1-qu)^2-\frac{qu}{Q}\theta_j^2\right)E_j(u).
$$

[OddRowShift](../RamifiedSiegelSeries/OddRowShift.lean) で第0行の係数の隣接比から導く。$E_j(q)=\theta_j/(Q-1)$ と、$u=q^{2m+1}$ 上の帰納法、多項式の一致から、$0\le j\le N$ について

$$
E_j(u)=
\prod_{k=0}^{N-j-1}\frac{q^{2k+2}u-1}{q^{2k+3}-1}
\prod_{k=N-j}^{N-1}\frac{q^{2k+2}-u}{q^{2k+3}-1},
\qquad E_{n-j}(u)=-E_j(u).
$$

この符号は二乗後の差分方程式だけからは読めない。初期点で $\theta_{n-j}=-\theta_j$ になることが決め手である。偶数次数の対称性と合わせた固有値は [README](../README.md) に記した。

$V$ の対称性で行と反転した列を交換し、$T$ の重みに関する自己共役性で転置すると、点対称の公式を得る。$i+j\ge n$ の側から書くと

$$
\beta^{2j}q^{(n-1)i} M_{ij} =
u^{(i+j-n)/2} q^{(n-1)(i+j)/2}\beta^{2i}M_{n-i,n-j}.
$$

この式は台の上では全指数が整数である。台の外では両辺とも零になる。特に $j$ が偶数なら

$$
M_{n,j}=\beta^{2n-j}w_{n-j}t^{j/2}H_{j/2},
$$

奇数なら零である。行列全体を第0行から復元すると、共通因子を外した各成分は次数 $\lfloor n/2\rfloor$ 以下の多項式になる。[continuedMatrixPoly_reflect](../RamifiedSiegelSeries/ContinuedReflection.lean) では負の実数上の無限個の正則点から点対称を多項式環で証明する。共通因子自体の極で有限値を与える主張は含めない。

## 4　有限環で二次形式を数える

$R$ を有限可換環とする。係数行列 $C$ の表す二次形式は $v^tCv$ である。$C$ 自体の対称性は要求しない。対称行列 $S$ とのペアリングを $\langle C,S\rangle=\sum_{i,j}C_{ij}S_{ij}$ とする。標準基底 $e_i$ と $e_i+e_j$ での評価から対角係数と混合係数を取り出せるため、全対称行列とのペアリングの一致は二次形式の一致と同値になる。ここで2は割らない。

原始加法指標 $\psi$ の条件は、各 $s\ne0$ に対し $\psi(as)\ne1$ となる $a$ があることである。$A(a)$ を、$a$ 枚の双曲平面による表現数、すなわち

$$
\sum_{\ell=1}^a (x_\ell^t v)(y_\ell^t v)=v^t C v\quad(\forall v)
$$

を満たす順序付きベクトル対の組の個数とする。指標直交性で右辺との一致を判定し、$x_\ell$ を先に足すと各平面から

$$
\sum_{x,y}\psi(x^t S y)=|R|^n \#\ker S = |R|^{2n}/\#\operatorname{im} S
$$

が出る。したがって $D=n(n+1)/2$ として

$$
A(a)|R|^D=|R|^{2an}\sum_{S=S^t}\psi(-\langle C,S\rangle)(\#\operatorname{im} S)^{-a}.
$$

[hyperbolic_density](../RamifiedSiegelSeries/Hyperbolic.lean) は、$2an<D$ の場合も含む。

## 5　分岐重み付きの打ち切り

$O$ を整域、$\pi\ne0$、$R_r=O/(\pi^r)$ とする。使う商環は有限とする。$\pi$ 倍による下のレベルからの加法的単射を $\iota$ とする。指標と重みは各レベルで次を満たすとする。

* $\psi_{r+1}(\iota x)=\psi_r(x)$。相殺を使う上のレベルで $\psi_{r+1}$ は原始的である。
* $W_{r+1}(\iota S)=W_r(S)$。
* 商環上の可逆行列 $g\equiv1\bmod\pi^c$ について $W_r(gSg^t)=W_r(S)$。

$H=C+C^t$ とする。$HX=\pi^h I$ を満たす整行列 $X$ の存在を [PolarBound](../RamifiedSiegelSeries/PolarBound.lean) と定義する。$H$ が分数体上可逆なら、これは $\pi^hH^{-1}$ の全成分が整であることと同値であり、$\det H\mid\pi^h$ は十分条件である。$2\mid\pi^e$ を満たす $e$ を選ぶ。常に使える別の選択は $e=h$ である。

$$
d=h+\max(c,1+\min(h,e)).
$$

$r\ge d$ のとき、レベル $r+1$ の和を $B=\pi^r S$ ごとに分ける。$B\ne0$ なら $B_{ij}\ne0$ を選び、$Hv=\pi^h e_i$、$t=r-h$、$g=1-a\pi^t v e_j^t$ と置く。$\pi^t$ は冪零なので $g$ は可逆であり、$B$ を固定しながらファイバーを置換する。位相は

$$
-\langle C,gSg^t\rangle=-\langle C,S\rangle+aB_{ij}-a^2\pi^{2t}S_{jj}v^t Cv
$$

に変わる。$t>h$ なら $2t\ge r+1$ である。残りの場合は $2\mid\pi^{t-1}$ なので $\pi^{t-1}=2b$ と書き、

$$
\pi^{2t}v^t Cv=\pi^{t+1}b(2v^t Cv)=\pi^{t+1}b\,\pi^h v_i=0
$$

を得る。ここで $2v^tCv=\pi^h v_i$ を利用した。2が零因子でもこの操作には支障がない。原始性により $\psi_{r+1}(aB_{ij})\ne1$ となる $a$ が取れるので、そのファイバーの和は零である。$B=0$ のファイバーはちょうど $\iota$ の像で、下のレベルの和を与える。

[weightedSum_stable](../RamifiedSiegelSeries/Truncation.lean) は以上から全レベルの安定性を示す。とくに $c=1$ で2が単元なら $h+1$、$h=0$ なら剰余標数にかかわらず1でよい。

## 6　通常の Siegel 多項式と密度

$(\pi)$ が極大で剰余体の位数が $q$ なら $|R_r|=q^r$ である。$\pi$ の冪で消える有限加群が零でなければ、$\pi$ で消える非零元が生成する部分加群は剰余体に同型である。商に移る帰納法から $\#\operatorname{im} S=q^{\ell(S)}$ を得る。像の位数は合同変換でも $\iota$ による持ち上げでも変わらない。

$$
P_r(X)=\sum_{S=S^t}\psi_r(-\langle C,S\rangle)X^{\ell(S)}
$$

は $X=q^{-a}$ において第4節の規格化表現数と一致する。この値は原始指標の選択に依存しない。評価点は無限個なので、多項式も同じである。したがって異なるレベルで原始指標を取り直してよい。

$d_0=h+1+\min(h,e)$ と置くと $r\ge d_0$ で $P_r=P_{d_0}$、かつ次数は $nd_0$ 以下となる。[stable_density_polynomial](../RamifiedSiegelSeries/StableDensity.lean) では剰余体の有限性から各レベルの有限性と原始指標の存在も導き、表現数だけを使った補間多項式の存在と一意性を証明する。

## 7　函数等式へ残った条件

切断を列、汎関数を行として書く。第5節を満たす重み族 $w_i,w'_i$ をそれぞれ $n+1$ 個とし、その有限和を行に並べて $W_r,W'_r$ とする。$K_j$ は第 $j$ 固有列、$\lambda_j$ は対応する固有値である。[finite_criterion](../RamifiedSiegelSeries/FiniteEquation.lean) は

$$
\left(\forall r\ge d,\quad W'_r M(u)=\gamma W_r\right)
\quad\Longleftrightarrow\quad
\left(\forall j=0,\ldots,n,\quad
\lambda_j W'_d(K_j)=\gamma W_d(K_j)\right)
$$

を示す。右辺の各評価は、重みを $\sum_i K_{ij}w_i$ とした一つの有限和になる。固有値が零でも成立する。反対向きの式も成り立ち $W_r\ne0$ なら、二つの局所係数の積は $M(u)M(u^{-1})$ の共通スカラーに一致する。

[続編](FunctionalEquation-ja.md)では、分岐切断の構成、有限和と Haar 積分の同定、積分から得られる絡作用素の有限行列表示、函数等式を扱う。そこでは積分行列を Hecke 作用素の特性多項式から計算する。階数1の Hecke 作用と Fricke 変換による一意性を使って第1節の超幾何表示との一致を全次数で証明し、q-Krawtchouk 固有列ごとのスカラー函数等式を導く。
