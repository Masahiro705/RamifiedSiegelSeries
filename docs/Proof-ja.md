# 分岐 Siegel 級数の偶数ブロックを対角化する

ここで証明するのは、明示された二通りの有限行列に対する代数的な恒等式である。局所積分からこの行列を計算する段階や、局所係数の解析接続は前提に含めていない。

## 1　行の順序と差分方程式

$q>1$ を実数とし、$(a;b)_k=\prod_{r=0}^{k-1}(1-ab^r)$ とする。まず次数 $n$ は任意とする。行因子 $\beta^i$ を除いた列を

$$
P_{ij}=\sum_{k=0}^{j}
\frac{(q^j;q^{-1})_k(-q^{n-j};q^{-1})_k(q^{n-i};q^{-1})_k}
{(q^n;q^{-1})_k(q^{-1};q^{-1})_k}q^{-k}
$$

と定める。変数 $x=q^{n-i}$ と Newton 多項式 $B_k(x)=\prod_{r<k}(q^r-x)$ を使うと、作用素

$$
(Tv)_i=(q^i-1)v_{i-1}+(q^n-q^i)v_{i+1}
$$

の作用は $B_{k+1}$ と $B_k$ の二項だけで書ける。具体的に $Q=q^n$ として

$$
TB_{k+1}=(Q/q^{k+1}-q^{k+1})B_{k+1}+(q^k-Q)(q^{k+1}-1)B_k.
$$

したがって隣接する二項の係数を比較すればよい。部分和に差分作用素をかけて固有値倍を引くと、その末項だけが残る。打ち切り次数 $k=j$ ではこの残差も消える。これで

$$
TP_{\bullet j}=(q^{n-j}-q^j)P_{\bullet j},\qquad P_{nj}=1
$$

を得る。固有値は狭義単調減少なので全列が基底をなす。実装は [Krawtchouk.lean](../RamifiedSiegelSeries/Krawtchouk.lean) と [Spectrum.lean](../RamifiedSiegelSeries/Spectrum.lean) にある。

## 2　二乗したとき失う情報

$n=2N$ として $p_j(i)=P_{2i,j}$、$0\le i\le N$ と置く。以後、行列の行・列には半分の添字を使うが、固有列の番号 $j$ は元のまま使う。$L=(T^2)_{\mathrm{even},\mathrm{even}}$ とすれば

$$
Lp_j=\mu_jp_j,\qquad \mu_j=(q^{2N-j}-q^j)^2.
$$

$T$ は偶数行と奇数行を交換し、$T^2$ はそれぞれを保つ。$a=q^{2N},\,x=q^{2i}$ のとき、下・中央・上の係数は

$$
D_i=(x-1)(x/q-1),\quad
B_i=(x-1)(a-x/q)+(a-x)(qx-1),\quad
U_i=(a-x)(a-qx).
$$

$i>0$ では $D_i>0$ なので、最終行の値と固有値が分かれば上へ向かって全行を復元できる。特に $p_{2N-j}=p_j$ である。$0\le j\le N$ に限れば二乗後の固有値もすべて異なる。$j=N$ の固有値は零だが、漸化式で割るのは $D_i$ なので問題は生じない。

## 3　可換性を有限差分に還元する

$b=q^{-2}$、$y=q^{2j}$ とし、この節では $i,j$ ともに行列の添字とする。共通のスカラーと対角共役を外した行列を $A_{ij}(u)=w_jG_{ij}(u)$ と書く。

$$
w_j=b^j\frac{(a;b)_j(a/q;b)_j}{(1/q;b)_j(b;b)_j}.
$$

$w_{j+1}D_{j+1}=w_jU_j$ より、$L$ はこの重みの双線形形式について自己共役である。したがって $LA=AL$ は核の二変数方程式 $L_iG=L_jG$ に帰着する。

[Hyper.lean](../RamifiedSiegelSeries/Hyper.lean) の対称な和の第 $k$ 項を $H_{ij,k}$ とし、$z=b^k$ と置く。次の式が有限差分の原始関数になる。

$$
C_{ij,k}=\frac{(1-z)(1-aq^2z)}{z}
\left(\frac{x}{q}H_{ij,k}-
\frac{qx(x-a/q)}{q^2x-1}H_{i+1,j,k}\right).
$$

具体的には $\Delta_k F_k=F_{k+1}-F_k$ として

$$
(L_i-L_j)H_{ij,k}=\Delta_k(C_{ij,k}-C_{ji,k}).
$$

$k=0$ では $1-z=0$、$k=N+1$ では $1-aq^2z=0$ であり、和をとると両端が消える。打ち切り因子が零になる $k=i+1$ でも式が成り立つように、上の式には隣の項自体を残した。[Kernel.lean](../RamifiedSiegelSeries/Kernel.lean) でこの相殺を行い、[Operator.lean](../RamifiedSiegelSeries/Operator.lean) で行列の可換性を導く。

元の非対称表示でも別の有限差分を構成できる。第 $k$ 項を $V_{ij,k}$ とすると、その原始関数は

$$
\frac{(1-z)(1-aq^2z)(1-aqz)}{z}
\left(\frac{x}{q}V_{ij,k}
-\frac{qx^2}{q^2x-1}V_{i+1,j,k}
-\frac{y}{y-aq^2}V_{i,j-1,k}\right).
$$

$j=0$ の補助項は [OldLeft.lean](../RamifiedSiegelSeries/OldLeft.lean) の移動公式で定める。$D_0=0$ なので本来の作用に影響しない。こうして $i<N$ で同じ方程式を得る。第0行は両表示で一致し、$i<N$ で $U_i\ne0$ だから、第1行から第 $N$ 行まで順に一致する。これが [Transformation.lean](../RamifiedSiegelSeries/Transformation.lean) の二つの有限和の変換公式である。

## 4　最終行の値を決める

列番号を再び $j$ とする。可換性と固有空間の一次元性から

$$
A(u)p_j=F_j(u)p_j,\qquad F_j(u)=(A(u)p_j)_N.
$$

最終行を直接展開する代わりに、両端の値を結ぶ。第0行から重みを除いた関数は $f_i(u)=(u;b)_i/(a/q;b)_i$ である。$p_j(0)$ が零なら上側の漸化式から全成分が零になり、$p_j(N)=1$ に反する。よって

$$
F_j(u)p_j(0)=\langle f(u),p_j\rangle_w
$$

で $F_j$ を決定できる。ここで次のベクトル恒等式を使う。

$$
(1-qu)(1-qu/a)f(q^2u)=
\left((1-qu)^2I-\frac{qu}{a}L\right)f(u).
$$

[Shift.lean](../RamifiedSiegelSeries/Shift.lean) では積の隣接比からこの等式を分母払いした形で証明する。自己共役性で $L$ を固有列へ移し、$p_j(0)$ を消去すると

$$
(1-qu)(1-qu/a) F_j(q^2u)=
\left((1-qu)^2-\frac{qu}{a}\mu_j\right) F_j(u).
$$

$f(1)$ は第0単位ベクトルであり、$w_0=1$ だから $F_j(1)=1$。$0\le j\le N$ について

$$
E_j(u)=
\prod_{r=0}^{N-j-1}\frac{q^{2r+1}u-1}{q^{2r+1}-1}
\prod_{r=N-j}^{N-1}\frac{q^{2r+1}-u}{q^{2r+1}-1}
$$

も同じ関係と初期値を満たす。$u=q^{2m}$ では左辺の係数は零にならない。したがって $m\ge0$ の全点で両者が一致する。一般の関数に対する一意性は主張しない。先に $F_j$ が多項式であることを示したので、無限個の点での一致から多項式恒等式を得る。[Endpoint.lean](../RamifiedSiegelSeries/Endpoint.lean) の証明はこの順序に依存している。

## 5　分母と符号を確認する

対称表示では $(uy;b)_i/(uy;b)_k$ などを先に尾積へ直す。非対称表示では第 $i$ 行に $\prod_{r<i}(u-b^{r+1})$ を掛ける。両者の一致を実係数多項式環で証明した後、複素数 $u$ に評価する。このため、途中の計算で課した一般位置の仮定は最終的な多項式恒等式から消える。

$D=\operatorname{diag}(\beta^{2i})$ とおく。元の行列は $M=\beta^{2N}c_N(u)D A(u)D^{-1}$ であり、$N\ge1$ では

$$
c_N(u)=u^{-N}\frac{(q^{-1};b)_N}{(q^{2N-2}/u;b)_N}
=(-1)^N q^{-N(N-1)}\frac{(q^{-1};b)_N}{(u;b)_N}.
$$

各因子を反転するとき一つずつ負号が出る。$N=0$ では空積で両辺が1になる。$N=1$ の場合には $c_1=(1-q^{-1})/(u-1)$ で符号を直接確認できる。

これで $M$ の固有値は $\beta^{2N} c_N(u)E_{\min(j,2N-j)}(u)$ となる。元の列番号で書いた式は [README](../README.md) を参照。さらに各因子を $u$ と $u^{-1}$ で掛けると列番号への依存が消え、

$$
M(u)M(u^{-1})=\lambda_0(u)\lambda_0(u^{-1})I
$$

を得る。これは偶数ブロックの有限行列に関する反転公式である。共通分母が零になる点で Lean の全域除算による値を解析的な極限と同一視してはならない。特異点で使える主張はスカラーを外した多項式恒等式と分母を払った恒等式である。
