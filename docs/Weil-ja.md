# 有限 Stone–von Neumann 定理から Weil 表現へ

研究ノート第13節の規約で、奇標数の有限体上の主張を扱う。すべての宣言は `RamifiedSiegelSeries.FiniteFourier` 名前空間にある。

非自明な中心指標を固定すると、既約 Heisenberg 表現は同型を除いて一つに決まる。ところが、各シンプレクティック変換を実現する同型にはスカラー倍の自由度が残る。これを取り除くため、反転が定める **偶部分と奇部分の行列式の比** を使う。

| 結果 | Lean |
| --- | --- |
| 任意の二つの既約模型の同値 | [stone_von_neumann_unique](../RamifiedSiegelSeries/StoneVonNeumann.lean) |
| 次元、および任意の模型への移送の一意性 | [stone_von_neumann_dimension, stone_von_neumann_weil](../RamifiedSiegelSeries/WeilModel.lean) |
| 位相空間の交代形式を保つ群全体での作用 | [fullWeil, fullWeil_restrict, fullWeil_injective](../RamifiedSiegelSeries/FullSymplectic.lean) |
| 原稿の行列群での作用 | [weilRepresentation, weil_covariance](../RamifiedSiegelSeries/WeilRepresentation.lean) |
| 生成元の三公式、二通りの一意性 | [weil_generators, weil_existsUnique, weil_existsUnique_of_upper](../RamifiedSiegelSeries/WeilFormulas.lean) |
| ユニタリ性 | [Implements.unitary, weil_unitary](../RamifiedSiegelSeries/WeilUnitary.lean) |
| 第13〜14節の圧縮行列との一致 | [weil_rank_compression](../RamifiedSiegelSeries/WeilFormulas.lean) |

## 1. 二つのシンプレクティック群

$K=\mathbb F_q$ は奇標数、$V$ は $K$ 上の有限次元空間、$B$ は非退化対称双線形形式とする。$d=\dim_K V$、$W=V^n$、$N=|W|=q^{dn}$ とし、

$$
 [x,y]=\sum_{i=1}^n B(x_i,y_i),\qquad
 \Omega((r,s),(t,u))=[r,u]-[t,s]
$$

と置く。$B$ の完全性を Lean では $y\mapsto B(-,y)$ の全射性で表している。$d$ の偶奇や Witt 指数に制限はない。

[FullSymplectic](../RamifiedSiegelSeries/FullSymplectic.lean) では $\Omega$ の交代性と非退化性を証明し、$\Omega$ を保つすべての $K$ 線形自己同型からなる群 $\mathrm{Sp}(W\oplus W,\Omega)$ を定義した。$V$ の次元が $d$ なら、作用する空間の次元は $2dn$ である。

原稿に現れる $\mathrm{Sp}_{2n}(K)$ には Mathlib の行列群を使う。行ベクトル $(r,s)$ に右から $g^{-1}$ を掛ける操作が、前者の群への準同型を与える。二つの Weil 表現はこの準同型による引き戻しで一致する。大きい群の作用は忠実で、行列群の作用も $V\ne0$ なら忠実である。

## 2. 任意の既約表現からデルタ関数を作る

Heisenberg 群 $H=(W\oplus W)\times K$ の積は

$$
 (p,z)(p',z')=(p+p',z+z'+\Omega(p,p')/2).
$$

非自明な加法指標 $\psi$ を固定する。[Schrödinger 模型](../RamifiedSiegelSeries/Heisenberg.lean) は $\mathcal S=\mathbb C^W$ 上の

$$
 (\rho(r,s,z)f)(x)=\psi(z+[x,s]+[r,s]/2) f(x+r)
$$

である。任意の非零複素ベクトル空間 $E$ 上の既約表現 $\pi$ が $\pi(0,0,z)=\psi(z)I$ を満たすとする。ここで $E$ の有限次元性や内積は仮定しない。

$T_y=\pi(y,0,0)$、$M_s=\pi(0,s,0)$、$A=\sum_s M_s$ と置く。群の積と指標直交性から

$$
 \sum_{y\in W}T_yAT_{-y}
 =\sum_{s\in W}\left(\sum_{y\in W}\psi([y,s])\right)M_s
 =N I_E.
$$

よって $A\ne0$ で、ある $v\ne0$ が $A$ の像に属する。$M_sA=A$ だから $v$ はすべての変調で固定される。これは $\mathcal S$ における $\delta_0$ の役割を果たす。対応を平行移動で延長して

$$
 U(f)=\sum_{x\in W}f(x)T_{-x}v
$$

と置く。$U\rho(a)=\pi(a)U$ は群の積から直接従う。$U(\delta_0)=v\ne0$ で、核と像はそれぞれ不変部分空間だから、両側の既約性により $U$ は全単射である。従って $\dim_{\mathbb C} E=N$ も結論として得られる。

[SchrodingerSchur](../RamifiedSiegelSeries/SchrodingerSchur.lean) では各点への射影が変調の線形結合であることから、$\rho$ と可換な作用素は対角的であり、平行移動との可換性からスカラーになることを示した。従って二つの同型 $U,U'$ は非零スカラー倍だけ異なる。

## 3. 射影表現のスカラーを消す

$g\in\mathrm{Sp}(W\oplus W,\Omega)$ は中心を固定して $H$ に作用する。$\rho$ をこの作用でひねっても中心指標と既約性が保たれる。第2節により

$$
 A_g\rho(a)=\rho(ga)A_g
$$

を満たす可逆な $A_g$ が存在する。$A_gA_h$ と $A_{gh}$ の差は非零スカラー倍である。

反転を $Pf(x)=f(-x)$ とする。$g$ が $-I$ と可換なので、$A_gPA_g^{-1}$ は $P$ のスカラー倍となる。デルタ関数の基底で $P$ のトレースを取ると、$x=-x$ の解は原点だけなので $1$ である。共役によるトレースの不変性から、このスカラーは $1$ である。

従って $A_g$ は偶関数と奇関数の空間 $\mathcal S^\pm$ をそれぞれ保つ。次の量は可逆な偶奇保存作用素の積に対して乗法的である。

$$
 D(A)=\frac{\det(A|_{\mathcal S^+})}{\det(A|_{\mathcal S^-})}.
$$

原点以外の各組 $\{x,-x\}$ は偶奇空間にそれぞれ一つずつ基底ベクトルを与え、原点だけが偶空間に一つ余る。従って $D(cA)=cD(A)$ である。そこで

$$
 \boxed{\omega(g)=D(A_g)^{-1}A_g}
$$

と定める。どの $A_g$ を選んでも同じ結果になり、$\omega(g)\omega(h)$ も $\omega(gh)$ も $gh$ を実現し、行列式比はともに $1$ である。一意性から $\omega(g)\omega(h)=\omega(gh)$ を得る。

[ParityDet](../RamifiedSiegelSeries/ParityDet.lean) では $P_\pm=(I\pm P)/2$ を使い、分子を $\det(AP_++P_-)$、分母を $\det(AP_-+P_+)$ として全空間上で扱う。対角作用素 $A f(x)=a(x)f(x)$ に関しては、各組で符号が逆になる関数を掛けて二つの作用素を比較し、$D(A)=a(0)$ を直接証明した。これはスカラーの計算とユニポテント作用の両方に使える。

[WeilLift](../RamifiedSiegelSeries/WeilLift.lean) の構成は、中心を固定し反転と可換に作用する任意の群で使える。さらに $U\omega(g)U^{-1}$ は $U$ を定数倍しても変わらないため、[任意の既約模型](../RamifiedSiegelSeries/WeilModel.lean)にも同じ構成が移る。

## 4. 原稿の三公式を導く

$\eta$ は $K$ の二次指標とする。以下の符号は [SymplecticAction](../RamifiedSiegelSeries/SymplecticAction.lean) の右からの逆行列作用に対応する。

$$
 n(S)=\begin{pmatrix}I&S\\0&I\end{pmatrix},\quad
 m(a)=\begin{pmatrix}a&0\\0&a^{-t}\end{pmatrix},\quad
 w=\begin{pmatrix}0&-I\\I&0\end{pmatrix}.
$$

$\mathrm{Gram}(x)_{ij}=B(x_i,x_j)$ とし、$\gamma=q^{-d/2}\sum_{v\in V}\psi(B(v,v)/2)$ と置く。

$$
 \begin{aligned}
 (\omega(n(S))f)(x)&=\psi\!\left(\tfrac12\operatorname{tr}(S\,\mathrm{Gram}(x))\right)f(x),\\
 (\omega(m(a))f)(x)&=\eta(\det a)^d f(xa),\\
 (\omega(w)f)(x)&=\gamma^{-n}q^{-dn/2}\sum_{y\in W}f(y)\psi(-[x,y]).
 \end{aligned}
$$

### 上側ユニポテント

第1式の右辺は $H$ の座標 $(r,s)$ を $(r,s-rS)$ に移す。対角作用素であり、原点での位相は $1$ だから行列式比も $1$ になる。よって [weil_upper](../RamifiedSiegelSeries/WeilRepresentation.lean) が従う。

### Weyl 元

正負の規格化 Fourier 変換を $F_+,F_-$、$D_1=\omega(n(I))$ と書く。共変性から $\omega(w)=cF_-$ である。群の関係式と作用素の関係式を組にして使う。

| 群の側 | 関数の側 | スカラーの条件 |
| --- | --- | --- |
| $w^4=1$ | $F_-^2=P$ | $c^4=1$ |
| $(w^{-1}n(I))^3=1$ | $(F_+D_1)^3=\gamma^n I$ | $c^3=\gamma^n$ |

両式から $c=\gamma^{-n}$ を得る。[WeilWeyl](../RamifiedSiegelSeries/WeilWeyl.lean) では $B$ の標準形を仮定せずにこの符号を決めた。

### Levi 部分群

共変性から $\omega(m(a))f(x)=\lambda(a)f(xa)$ と書ける。$\lambda$ は $\mathrm{GL}_n(K)$ の一次指標である。対称な可逆行列 $a$ に対し

$$
 n(a)w\, n(a^{-1})w\, n(a)=m(a)w
$$

を $\delta_0$ に作用させ、原点の値を比較する。$\omega(w)\delta_0$ は値 $\gamma^{-n}q^{-dn/2}$ の非零定数関数だから、

$$
 \lambda(a)=\gamma^{-n}q^{-dn/2}
 \sum_{x\in W}\psi\!\left(\tfrac12\operatorname{tr}(a^{-1}\mathrm{Gram}(x))\right).
$$

対角行列では各列に分離できる。[WeilGaussScale](../RamifiedSiegelSeries/WeilGaussScale.lean) では $B$ の直交基底を使って各列の和を一次元に帰着し、係数を $b\in K^\times$ 倍すると和が $\eta(b)^d$ 倍になることと $\gamma^2=\eta(-1)^d$ を証明した。$a=I$ と比較して $\lambda(a)=\eta(\det a)^d$ を得る。

$i\ne j$ に対し、$i$ 番目だけ $2$ である対角行列で $I+tE_{ij}$ を共役すると $(I+tE_{ij})^2$ になる。従って一次指標はこれらの行列で $1$ を取る。[LeviCharacter](../RamifiedSiegelSeries/LeviCharacter.lean) の行列消去と [WeilLevi](../RamifiedSiegelSeries/WeilLevi.lean) により、全可逆行列について結論が従う。

### 何が一意か

任意の $g\in\mathrm{Sp}_{2n}(K)$ は $n(S)m(a)w n(T)(w n(U)w^{-1})$ と分解できる。[WeilFormulas](../RamifiedSiegelSeries/WeilFormulas.lean) にはこの分解に基づく二つの一意存在定理がある。

1. `weil_existsUnique` は三公式を満たす群準同型がちょうど一つ存在することを述べる。
2. `weil_existsUnique_of_upper` は共変性と上側ユニポテントの公式だけから同じ準同型を特徴付ける。上の Weyl 元と Levi 部分群の計算は、これら二条件を満たす任意の準同型に適用できる。

共変性だけを課すと、群の一次指標を掛けても共変性は変わらない。どちらの定理でも一意性に使う条件を明記している。特に $q=3,\ n=1$ も除外していない。

## 5. ユニタリ性と圧縮行列の位相

[WeilUnitary](../RamifiedSiegelSeries/WeilUnitary.lean) では計数測度のエルミート形式を用いた。共変性を満たす $A$ について $A^*A$ は Heisenberg 作用と可換なので正のスカラー倍になる。$A$ が有限位数なら、そのスカラーは $1$ である。有限群の表現の各元にこの議論を適用する。

[前編](DifferenceFourier-ja.md) の $P_N$ は実際に $\omega(n(S))$ の平均である。第13節の $C$ は $P_NF_-P_N$ の階数空間上の行列なので、Weyl 元の作用を圧縮する場合には位相が残る。零 Gram 集合への階数関数の持ち上げを $L$ とすると、

$$
 P_N\,\omega(w)\,P_N L(f)=\gamma^{-n} L(Cf).
$$

これを `weil_rank_compression` が証明する。行列 $C$ を局所絡作用素の極限と比較するときには、この位相を取り除いた Fourier 変換を使っている。

ここでの一意性と線形化は有限 Heisenberg 群についての定理である。実数体や非アルキメデス局所体上の無限次元ユニタリ表現、メタプレクティック被覆は扱っていない。
