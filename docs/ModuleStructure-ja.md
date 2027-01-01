# 分岐 Siegel 級数の明示的基底・Smith 標準形・特殊化

[加群判定定理](Module-ja.md) の仮定と規格化を引き継ぐ。以下の結果はすべて $n=0$ を含む。$A=\mathbb C[T]$、$V_n=A[Y]_{\le n}$、$\mathcal M_n=\sum_B A P_B$ とする。$P_B$ の $Y^j$ 係数は標準切断の $S_{n-j}$ である。以下では $Y$ の次数の昇順で添字を付ける。

## 1　判定条件を同時に満たす基底

$$
 H_r=\prod_{a=0}^{r-1}(Y^2-\varepsilon q^{2a+1}),\quad
 Q_j=Y^{j\bmod2}H_{\lfloor j/2\rfloor},\quad
 f_r=T^2-q^{-2r},\quad
 W_j=\prod_{j<2r<n} f_r,\quad w_j=T^j W_j.
$$

空積は $1$ とする。$0\le j\le n$ に対し次の直和を得る。

$$
 V_n=\bigoplus_{j=0}^{n} A Q_j,\qquad
 \mathcal M_n=\bigoplus_{j=0}^{n} A b_j,\qquad b_j=w_j Q_j .
$$

**証明。** $Q_j$ は次数 $j$ のモニック多項式なので、単項式基底からの変換は対角成分がすべて $1$ の三角行列である。$w_j$ もモニックなので $b_j$ は一次独立である。

各 $b_j$ の $Y^k$ 係数は $k\le j$ なら $T^j$ で割れ、$k>j$ なら零である。$0<2r<n$ とする。$j<2r$ なら $f_r\mid W_j$ から $b_j(\pm q^{-r},Y)=0$。$j\ge2r$ なら $r\le\lfloor j/2\rfloor$ から $H_r\mid Q_j$。よって加群判定定理により $b_j\in\mathcal M_n$。

逆に $0\ne P\in\mathcal M_n$ とし、$j=\deg_Y P$、$c=[Y^j]P$ とおく。判定条件の前半から $T^j\mid c$。$j<2r<n$ なら $P(\pm q^{-r},Y)$ は次数が高々 $j$ で、次数 $2r$ の $H_r$ で割れる。従って両方とも零であり、$c(\pm q^{-r})=0$。二点は相異なるから $f_r\mid c$。$q>1$ より異なる $r$ の $f_r$ は互いに素で、各 $f_r$ は $T$ とも互いに素である。よって $w_j\mid c$。

ここで $P$ を $P-(c/w_j)b_j$ に置き換える。加群への所属を保ち、零になるか $Y$ 次数が真に減る。この操作を繰り返すと求める展開が得られる。定数項も $w_0=W_0$ で割って消す点に注意する。これで同時に各 $P_B$ を基底に展開する手順が得られた。各 $b_j$ 自身が単独の $P_B$ である必要はない。

## 2　Smith 標準形と商加群

$\mathcal M_n\hookrightarrow V_n$ の上記基底での行列は $\operatorname{diag}(w_0,\ldots,w_n)$ である。$T^j$ の整除順と $W_j$ の整除順は逆なので、一般にこの段階では Smith 標準形に達していない。モニックな不変因子は

$$
 \boxed{d_i=T^iW_{n-i}
 =T^i\!\!\prod_{\substack{0<2r<n\\n+1-2r\le i}}\!(T^2-q^{-2r})}
 \qquad(0\le i\le n).
$$

**可逆変換の構成。** $\gcd(T^n,W_0)=1$ より $aT^n+cW_0=1$ を選び、$p=aT^n$ とする。$T^n\mid p$ かつ $W_0\mid 1-p^2$。$Q$ 座標の各対 $(i,n-i)$、$i<n-i$ に次の行列を同時に作用させる。$i=n-i$ は固定する。

$$
 U_p=\begin{pmatrix}1-p^2&p\\ p(2-p^2)&p^2-1\end{pmatrix}.
$$

ブロックごとに $U_p^2=I$、$\det U_p=-1$ である。この全体の変換を $U$ と書く。$T^n$ を法とすると各ブロックは $\operatorname{diag}(1,-1)$、$W_0$ を法とすると二座標の交換である。従って $x=(x_i)$ に対し

$$
 \begin{aligned}
 &\forall i,\quad T^iW_i\mid (Ux)_i\\
 &\iff\ (\forall i,\ T^i\mid x_i)\ \land\ (\forall i,\ W_i\mid x_{n-i})\\
 &\iff\ \forall i,\quad d_i\mid x_i .
 \end{aligned}
$$

最初と最後の行で $T$ と各 $W_j$ の互いに素性を使った。$E(x)=\sum_i (Ux)_iQ_i$ とおけば、$E$ は $A^{n+1}$ から $V_n$ への同型で、$x\mapsto E((d_ix_i)_i)$ は $A^{n+1}$ から $\mathcal M_n$ への同型である。これで包含写像の両側の基底変換が得られる。$W_{n-i}\mid W_{n-i-1}$ より $d_i\mid d_{i+1}$。また $n-i<2r$ は整数条件 $n+1-2r\le i$ と同値である。従って上記の対角形が Smith 標準形であり

$$
 V_n/\mathcal M_n\simeq\bigoplus_{i=0}^{n} A/(d_i).
$$

Lean では $Q$ 座標による $V_n\simeq A^{n+1}$ のもとでこの商同型を与えた。有限個の直和は有限直積として表した。

**検算。** 各 $f_r$ は最後の $2r$ 個の不変因子に現れる。よって
$\prod_i d_i=T^{n(n+1)/2}\prod_{0<2r<n} f_r^{2r}=\prod_j w_j$。
例えば $n=3$ では $w=(f_1,Tf_1,T^2,T^3)$、$d=(1,T,T^2 f_1,T^3 f_1)$ となる。$n=4$ でも $f_2$ は現れない。

## 3　特殊化で区別する二つの空間

$x\in\mathbb C$ とし、実際の生成多項式の値の張る空間を
$L_x=\operatorname{span}_{\mathbb C}\{P_B(x,Y)\}_B$ とおく。係数評価 $A\to\mathbb C$ は全射なので、$L_x$ は $\mathcal M_n$ の評価像に等しい。従って

$$
 L_x=\bigoplus_{\substack{0\le j\le n\\w_j(x)\ne0}}\mathbb C Q_j .
$$

$Q_j$ は $T$ に依存せず、モニックで次数が異なるから、残った項はすべて一次独立である。

* $x=0$ では $W_0(0)\ne0$ で、$j=0$ だけが残る。従って $L_0=\mathbb C\cdot1$。
* $x=\pm q^{-r}$、$0<2r<n$ では $j\ge 2r$ の項だけが残る。これらはすべて $H_r$ の倍数で、$Q_j/H_r$ は次数 $j-2r$ のモニック多項式である。従って $L_x=H_r\mathbb C[Y]_{\le n-2r}$。
* その他の $x$ では全項が残り、$L_x=\mathbb C[Y]_{\le n}$。$n$ が正の偶数なら $\pm q^{-n/2}$ もこの場合である。

$$
 \dim_{\mathbb C}L_x=
 \begin{cases}
 1 & x=0,\\
 n+1-2r & x=\pm q^{-r},\quad 0<2r<n,\\
 n+1 & \text{その他}.
 \end{cases}
$$

一方、抽象的なファイバー $\mathcal M_n/(T-x)\mathcal M_n$ では $b_j$ の剰余類がすべて基底として残り、次元はどの $x$ でも $n+1$ である。実際、$b_j$ 座標の評価は $\mathbb C^{n+1}$ への全射で、その核は係数がすべて $T-x$ で割れる元の集合である。このファイバーから $L_x$ への自然な全射は $[b_j]\mapsto w_j(x) Q_j$ なので、核は $w_j(x)=0$ となる $[b_j]$ が張る。従って核の次元は順に $n,2r,0$ である。

## 4　Lean での対応

名前空間の共通部分は `RamifiedSiegelSeries.Local.SiegelModule`。以下は既存の判定定理を呼び、同じ局所データと生成集合を使う。補足の数値例・行列式による検算・核次元の算術は上の手計算である。

| 対象 | Lean の宣言 |
| --- | --- |
| $b_j$ の所属・最高次係数の整除 | Explicit.b_criterion, Explicit.top_dvd |
| 実際の加群の基底 | Datum.basis_span, Datum.explicitBasis, Datum.explicitBasis_apply |
| $d_i$ の積表示と整除鎖 | Explicit.d_formula, Explicit.d_monic, Explicit.d_chain |
| 可逆変換と整除の移動 | Explicit.reflect_twice, Explicit.reflect_iff |
| 包含写像の対角化 | Datum.smith_coordinates, Datum.smith_normal_form |
| $Q$ 座標での商加群同型 | Datum.inQ, Datum.CyclicDecomposition, Datum.smith_quotient |
| 特殊化で残る $Q_j$ の張る空間 | Datum.specialized_basis_span, Datum.specialized_active |
| 原点・例外点・一般点の次元 | Datum.specialized_zero, Datum.specialized_exceptional, Datum.specialized_generic |
| 抽象ファイバーの次元 | Explicit.fiber_of_basis, Datum.abstract_fiber |

上記の $q$ は Explicit 内で引数 z と書き、Datum 内では実際の剰余体の位数を使う。多項式環の内側の X が $T$、外側の X が $Y$ である。特殊化は多項式への係数評価として行うので、例外点における積分の収束は要求しない。

### 再検証

リポジトリのルートから次を実行する。後者は全モジュールを対象に公理を調べ、証明本体と依存先をエクスポートし、con-leche で再検証する。

~~~sh
lake build RamifiedSiegelSeries.ModuleFiber
python3 scripts/verify.py
~~~
