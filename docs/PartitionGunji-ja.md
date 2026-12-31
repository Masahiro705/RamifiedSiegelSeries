# 佐藤–廣中型分割和と局所密度、Gunji の $U(p)$ と q-Krawtchouk 基底

最初に見る定理は [Local.PadicModel.partition_density_equation](../RamifiedSiegelSeries/PadicGunji.lean) である。任意の奇素数 $p$ に対し、加法指標、乗法指標、平方根を次数と Fourier 指数に先立って選ぶ。すべての正の次数、指数列、単数部に対して、積分・分割和・部分密度を一つの多項式で記述し、さらに分割和の函数等式を与える。

行列の関係だけを知りたい場合は [Gunji.krawtchouk_reflection](../RamifiedSiegelSeries/GunjiExplicit.lean) を参照。Gunji の三角行列で書いた反射と、q-Krawtchouk 基底での対角化が同じ絡作用素を表すことを、共通のスカラーも含めて証明した。以下の Lean 名には `RamifiedSiegelSeries.` を補う。

## 1. 同じ多項式を三つの方向から決める

$O$ を離散付値環、$\pi$ を素元、$F$ を分数体、$q$ を有限剰余体の位数とする。$2\in O^\times$ とし、導手 $O$ の加法指標 $\psi$、単数上で非自明な分岐二次指標 $\omega$ を使う。対称行列の整数格子の体積は 1 とする。指数の規約は

$$
 \sigma=s+\frac{n+1}{2},\qquad T=q^{-\sigma},\qquad
 D_A=\operatorname{diag}(\pi^{A_i}\alpha_i),\quad \alpha_i\in O^\times.
$$

$t=0,\ldots,n$ は標準切断の番号である。$Y^{n-t}$ を使って階数を記録する母関数と、$T$ による次数は区別する。

| 入口 | 証明したこと |
| --- | --- |
| [JacquetPolynomial](../RamifiedSiegelSeries/JacquetPolynomial.lean) | 安定化された積分から $P_t$ を定め、$P_t(q^{-\sigma})=S_t(D_A,\sigma)$ をすべての複素数 $\sigma$ で証明。負の整数での値から一意性を得る |
| [PartitionComparison](../RamifiedSiegelSeries/PartitionComparison.lean) | 十分深い有限和、安定値、絶対収束域の実際の積分と分割和を比較。収束の十分条件は $\Re\sigma>n(n+1)/2$ |
| [PartitionCoefficients](../RamifiedSiegelSeries/PartitionCoefficients.lean) | $P_t$ と分割和の多項式の等式、および任意の $k$ での係数等式 |
| [GunjiSpecialization](../RamifiedSiegelSeries/GunjiSpecialization.lean) | $\omega(\pi)=1$ での部分密度から $P_t(q^{-(a+1)})$ を得る。すべての $a\ge 0$ での値が $P_t$ を一意に決める |

### 全係数での主張

[InsertionWeights](../RamifiedSiegelSeries/InsertionWeights.lean) で定義した重みを $W(c;T)$ とする。$c$ は対合とブロックラベルの組であり、正の深さの同値類が負の付値の各ブロックになる。非負部分は隙間なく詰めたラベルで保持する。$x_i(c)$ は深さである。$A$ を昇順にすると、任意の $k\ge0$ で

$$
 [T^k]P_t(T)=
 \sum_{\substack{c\in\mathcal D(A,t)\\ \sum_i x_i(c)=k}}W(c;1).
$$

`Local.jacquetPolynomial_coeff` は任意順の入力に同じ置換を指数と単数部の両方に施す。昇順なら `jacquetPolynomial_coeff_monotone` で置換を省ける。空和、$t=n$、同率最大、最上位での相殺、次数上界より上の係数を含む。分割和を積分の定義に使わず、両側で一段差を証明してから次の三段階で比較した。

1. **非負部分の規格化。** [BlockMass](../RamifiedSiegelSeries/BlockMass.lean) は最初の添字が固定点か互換に属するかで、同じラベル上の対合を分解する。$r=q^{-1}$ でブロック質量は $b_0=1,\ b_1=1-r$ および
   $b_{j+2}=(1-r)b_{j+1}+r(1-r^{j+1})b_j$
   を満たす。先頭ブロックの位置の和を [TailGaussian](../RamifiedSiegelSeries/TailGaussian.lean) で取り、[TailMass](../RamifiedSiegelSeries/TailMass.lean) で非負部分をすべて足すと 1 になることを示す。この規格化と最高深さの合流公式から [series_unit](../RamifiedSiegelSeries/PartitionUnit.lean) が単数型の積公式を与える。
2. **同率最大を一つ下げたときの交換。** [series_swap](../RamifiedSiegelSeries/PartitionSwap.lean) は隣り合う $(e+1,e)$ と単数部を一緒に交換する。両座標の上限をいったん $e+1$ に揃え、許容されない配置を零として同じ有限集合で和を取る。深さ $e+1$ で、相手が左にあるか、固定点か、右にあるかを区別する。通常は隣接互換による共役を使う。二点がともにこの深さで内部に閉じる場合、二つの固定点と一つの互換を交換する。対合による二項和が不変となる鍵が [top_step と top_pair](../RamifiedSiegelSeries/SwapIdentity.lean) である。[SwapPair](../RamifiedSiegelSeries/SwapPair.lean) は交差・入れ子による $q$ の変化を、[SwapRho](../RamifiedSiegelSeries/SwapRho.lean) は $\rho$ の二列の変化を扱う。
3. **帰納法。** [valuation_induction](../RamifiedSiegelSeries/PartitionInduction.lean) の条件は $i<j\Rightarrow A_i\le A_j+1$ である。一番右の最大値を末尾まで送るとき、通過する指数はすべて一つ下に限られる。これで上の隣接交換だけで足りる。末尾で指数を下げる項と座標を削除する項の両方に帰納法を使う。[PartitionRecursion](../RamifiedSiegelSeries/PartitionRecursion.lean) は積分側で先頭に置く座標を置換で合わせる。

## 2. 局所密度のどの部分が分岐 Siegel 級数になるか

$R=O/\pi^r O$ 上で
$L_a=\langle1,\pi\rangle\perp\langle1,-1\rangle^a$
を考える。[gunjiCount](../RamifiedSiegelSeries/GunjiCount.lean) は $R^n$ からこの二次形式への線形写像で、引き戻しが $v\mapsto v^t D v$ となるものの個数である。正規化は

$$
 \alpha_r(D,L_a)=
 \#\operatorname{Rep}_R(D,L_a)
 \frac{|R|^{n(n+1)/2}}{|R|^{(2a+2)n}}.
$$

有限 Fourier 変換でこの表現数を対称行列 $S$ にわたる和に直す。$S$ を $R$ 上で合同対角化したときの非零の対角成分数が $n-t$ の部分を $\alpha_{r,t}$ と書く。例えば $\pi\bmod\pi^2$ は非零なので数える。剰余体への還元だけではこの条件を判定できない。[GunjiRank](../RamifiedSiegelSeries/GunjiRank.lean) は、この条件と標準切断の台との同値を証明する。$\alpha_{r,t}$ は Fourier 和の部分和であり、表現写像の部分集合の個数と解釈する必要はない。

$G=\sum_{x\in O/\pi O}\bar\omega(x)\psi(\pi^{-1}x)$ と置く。$G^2=\omega(-1)q$ である。$\omega(\pi)=1$ のとき、$(D+D^t)^{-1}\pi^h$ が整数行列で $r>h$ ならば

$$
 \alpha_{r,t}(D,L_a)=G^{n-t}S_t(D,a+1),\qquad
 \alpha_r(D,L_a)=\sum_{t=0}^n G^{n-t}S_t(D,a+1).
$$

[GunjiPivot](../RamifiedSiegelSeries/GunjiPivot.lean) は一変数の二次平均を二つの連続する深さで掛ける。[GunjiWeight](../RamifiedSiegelSeries/GunjiWeight.lean) は合同変換不変性と対角化で任意次数に移す。[GunjiDensity](../RamifiedSiegelSeries/GunjiDensity.lean) では安定化の前にも有限和の等式が成立する。対角入力で $r>\max A_i$ なら各部分は $G^{n-t}P_t(q^{-(a+1)})$ に等しい。

[GunjiCRT](../RamifiedSiegelSeries/GunjiCRT.lean) はさらに大域環上の合同条件を扱う。互いに素な有限個のイデアルの冪を法とする表現数と正規化密度は、各法の値の積になる。`gunjiDensity_crt_partition` はその一つの剰余環と $O/\pi^rO$ の同型、係数と行列の対応を入力とし、該当する因子を分割和の母関数に置き換える。

## 3. Gunji の行列と q-Krawtchouk 基底

$X=q^\sigma$、$Y=q^{n+1}/X$、$Q=q^n$、$u=X^2/q^{n+1}$、$\chi=\omega(-1)$、$\beta^2=\chi/q$ とする。以下の $Y$ は反射後のパラメータである。$p$ 進特殊化では $\beta=G/p$ を選んだ。

### 3.1 三角行列を対角化する

[Gunji.M](../RamifiedSiegelSeries/GunjiUp.lean) を $U_X$ と書く。Gunji の二次指標の $U(p)$ 行列から全成分共通の重さの因子を除いたもので、行と列は $0,\ldots,n$。$\tau(j)=j(j+1)/2$ とおくと、$j=i+2r$ で

$$
 (U_X)_{ij}=\frac{X^i}{q^{\tau(j)}}\chi^r q^{r^2}
 \frac{\prod_{k=i+1}^j(q^k-1)}{\prod_{k=1}^r(q^{2k}-1)}
$$

となり、他の成分は零である。ここで第二上対角までの行列 $D_X$ を

$$
 (D_X)_{ii}=X^2/q^i+q^{i+1},\qquad
 (D_X)_{i,i+2}=-\chi\,\frac{(q^{i+1}-1)(q^{i+2}-1)}{q^{i+1}}
$$

で定める。[D_mul_M](../RamifiedSiegelSeries/GunjiUpCommutation.lean) が $D_X U_X=U_X D_X$ を示す。$D_X$ の対角成分が相異なるとき [GunjiUpBasis](../RamifiedSiegelSeries/GunjiUpBasis.lean) と [GunjiUpProducts](../RamifiedSiegelSeries/GunjiUpProducts.lean) は、対角が 1 の上三角行列 $B_X$ と逆行列 $C_X$ を明示し、

$$
 B_X U_X C_X=\operatorname{diag}(X^i/q^{\tau(i)})
$$

を証明する。$D_X$ の隣り合う同じ偶奇の添字だけを使うので、$B_X,C_X$ の成分は一次の漸化式から積で得られる。

### 3.2 $D_X$ を q-Krawtchouk 基底に移す

$K=$ `fullK q β n` は列を q-Krawtchouk 固有ベクトルとする行列で、行因子 $\beta^i$ を含む。$Z'=K^{-1}\operatorname{diag}(q^{-i})K$ とする。[spectralD_tridiagonal](../RamifiedSiegelSeries/GunjiTridiagonal.lean) は

$$
 (K^{-1}D_X^t K)_{ij}=q Z'_{ij}
 \begin{cases}
   Q(u+1)&i=j,\\
   Qu-q^{2j+1}&i=j+1,\\
   Qu-q^{2(n-j)+1}&i=j-1,\\
   0&|i-j|>1
 \end{cases}
$$

を与える。ここでの転置は、cusp の関数を並べて左から作用させる規約と、切断の係数列への作用との変換である。

証明の中心は [GunjiWalk](../RamifiedSiegelSeries/GunjiWalk.lean) と [GunjiBands](../RamifiedSiegelSeries/GunjiBands.lean) にある。行因子を除いた固有列 $v$ の固有値を $\theta_j=q^{n-j}-q^j$ とする。$Z_i=q^{-i}v_i$ と $L_i=(1-q^{-i})v_{i-1}$ を同時に調べる。$L_0=0$ とする。三重対角作用素を $J$ とすると

$$
 JZ=\theta_j Z/q+(q-q^{-1})L,\qquad
 JL=q\theta_j L+(q-q^{-1})Q Z-(q-1)(Q+q^{-1})v.
$$

第 $i$ 固有成分に射影すると、$i\ne j$ で右端の $v$ が消える。残った二元連立方程式から、非零になり得るのは $i=j\pm1$ だけと分かる。この計算は $j=0,n$ でも有効である。

一方、絡作用素 $\mathcal M(u)=$ `rawMatrix q u β n` の固有値を $\lambda_j$ とすると、[GunjiRatio](../RamifiedSiegelSeries/GunjiRatio.lean) により

$$
 (Qu-q^{2j+1})\lambda_{j+1}=(Q-uq^{2j+1})\lambda_j .
$$

上の非対角成分がこの式に一致することから、[GunjiReflection](../RamifiedSiegelSeries/GunjiReflection.lean) は

$$
 D_Y^t\mathcal M(u)=u^{-1}\mathcal M(u)D_X^t,
 \qquad
 U_Y^t\mathcal M(u)=\frac{q^{\tau(n)}}{X^n}\mathcal M(u)U_X^t
$$

を導く。二つ目の移行には補助スペクトルの単純性を使う。$U_X$ と $\mathcal M(u)$ に対して別々の基底が使われ、$X$ と $Y$ を交換するときの作用がこの等式で結び付く。

### 3.3 共通のスカラーも決める

$$
 g_i(X)=\beta^i\prod_{k=1}^{\lfloor i/2\rfloor}
 \frac{X^2-q^{2k}}{X^2-q^{2i+1-2k}},
 \qquad
 (R_{Y,X})_{i,n-i}=\frac{g_{n-i}(Y)}{g_i(X)}.
$$

$R_{Y,X}$ の他の成分は零とする。[channel_eq と raw_reflection](../RamifiedSiegelSeries/GunjiExplicit.lean) の等式は

$$
 B_X\mathcal M(u)^t C_Y=g_n(X) R_{Y,X},
 \qquad
 \mathcal M(u)^t=g_n(X)\,C_X R_{Y,X} B_Y.
$$

反対角以外の消滅は [GunjiChannel](../RamifiedSiegelSeries/GunjiChannel.lean) で証明した。残る $n+1$ 個の成分を決めるために、[GunjiAdjacency](../RamifiedSiegelSeries/GunjiAdjacency.lean) で $J$ に行因子を戻した作用素と $\mathcal M(u)$ の可換性を使い、三角基底で主対角の両側一つずつを計算する。これで反対角成分の間に一次の漸化式が出る。[GunjiGamma](../RamifiedSiegelSeries/GunjiGamma.lean) で上の積が同じ関係を満たすことを示し、$\mathcal M(u)_{0n}=1$ から全体を決める。

代数的な商の等式には、スペクトルの衝突や分母の零を避ける条件が付く。[GunjiIntegral](../RamifiedSiegelSeries/GunjiIntegral.lean) は実際の絡積分について、$\Re\sigma>n(n+1)/2$ の全域でこの同定を証明する。[GunjiRegular](../RamifiedSiegelSeries/GunjiRegular.lean) は各点の十分小さな除外近傍で必要な条件が同時に成り立つことを示す。

## 4. 局所係数と分割和だけの函数等式

$S(s)$ は中心化した標準切断ごとの級数の列とし、
$H_i(s)=g_i(X)(B_X S(s))_i$ とする。$X=q^{s+(n+1)/2}$ である。[siegel_gunji_equation](../RamifiedSiegelSeries/GunjiEquation.lean) により、すべての $i$ で

$$
 g_n(X)H_{n-i}(-s)=\gamma(D,s) H_i(s).
$$

$\gamma(D,s)$ は既存の [q-Krawtchouk 函数等式](FunctionalEquation-ja.md) と同じ局所係数であり、収束域では行列式を使った局所積分として与えられる。$S_n=1$ と三角性から $H_n(s)=g_n(X)$。$i=n$ とすれば $\gamma(D,s)=H_0(-s)$ が得られる。従って

$$
 \boxed{H_n(s) H_{n-i}(-s)=H_0(-s) H_i(s)}.
$$

[gunji_partition_equation](../RamifiedSiegelSeries/GunjiPartition.lean) では各 $S_t$ に佐藤–廣中型分割和を入れた形で、この恒等式と $H_0(-s)\ne0$ を各点の除外近傍で証明する。極で商を直接評価していない。次数ごとの多項式の係数等式は第 1 節の通り、すべての次数で成立する。

## 5. 論文との対応と範囲

- [Gunji, On the Fourier coefficients of the Siegel Eisenstein series of odd level and the genus theta series](https://doi.org/10.1016/j.jnt.2022.01.004) の部分密度の問題に対し、第 2 節の格子と指標で有限 Fourier 変換から局所的に証明した。
- [Gunji, On the functional equations of Siegel Eisenstein series of an odd prime level](https://arxiv.org/abs/2306.10696) の Theorems 1.2–1.3 で現れる二次指標の三角基底と反射を扱う。論文の変数を $s_{\rm G}$ とすれば $X=p^{2s_{\rm G}}$ に対応する。
- [Gunji, Recursion formulas for the Fourier coefficients of Siegel Eisenstein series of an odd prime level](https://arxiv.org/abs/2504.17245) の §2 の行列と Propositions 2.5–2.6 に対応する積表示を扱う。ここは $X=p^{s_{\rm G}}$ に対応する。

この形式化では二次指標の明示行列を入力とし、それが実際の局所絡作用素と結び付くことを証明した。大域 Hecke 二重剰余類からの行列の導出、大域 Eisenstein 級数の構成・解析接続・函数等式、種平均テータ級数との等式、自明指標の場合、上記の論文にあるすべての再帰公式は範囲に含めていない。第 2 節の積は有限合同条件に対するものである。
