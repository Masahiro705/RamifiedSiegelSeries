# 大域 Siegel–Eisenstein 級数の絶対収束域

## 1. 行列表示と大域級数

$n\ge 1$ とし、$Z=X+iY$ を Siegel 上半空間の任意の点とする。整数行列 $C,D\in M_n(\mathbf Z)$ が $CD^t=DC^t$ を満たし、横に並べた行列 $(C\ D)$ の最大小行列式の最大公約数が 1 であるとき、これを原始対と呼ぶ。$U\in\mathrm{GL}_n(\mathbf Z)$ による $(C,D)\sim(UC,UD)$ の商を $\mathcal P_n$ とする。

$$
\mathcal E_n(Z,u)=\sum_{[C,D]\in\mathcal P_n}|\det(CZ+D)|^{-u}
\quad\text{が絶対収束する}\quad\Longleftrightarrow\quad
\Re u>n+1.
$$

[GlobalSharpConvergence](../RamifiedSiegelSeries/GlobalSharpConvergence.lean) の主定理は以下の形をとる。名前空間は `RamifiedSiegelSeries.Spherical` である。

```lean
import RamifiedSiegelSeries.GlobalSharpConvergence
open RamifiedSiegelSeries.Spherical

example {n : ℕ} (z : SiegelPoint n) (hn : 0 < n) (u : ℂ) :
    (Summable fun p => z.matrixDenominator p ^ (-u.re)) ↔ (n : ℝ) + 1 < u.re :=
  z.sharp_matrix_absolute_iff hn u
```

`sharp_matrix_iff` は複素数値の項に対する順序に依存しない `Summable`、`sharp_matrix_real_iff` は実指数の正項級数、`matrix_boundary` は境界での発散を述べる。次数 0 の商には 1 項しかない。`matrix_all_degrees` はこの例外も含む。

実群上で $L=(C\ D)g$ を行列とし、$V=\det(LL^t)$ を行格子の共体積の二乗とする。$g_Z$ を $Z$ の標準リフトとすると

$$
V(\gamma,g_Z)=\frac{|\det(CZ+D)|^2}{\det Y},\qquad
E(g_Z,s)=(\det Y)^s\mathcal E_n(Z,2s).
$$

[項ごとの等式](../RamifiedSiegelSeries/GlobalSharpMatrix.lean) `matrixTerm_coset` と収束の同値 `summable_matrix_iff` はすべての複素指数で成り立つ。和の等式 `matrixSeries_eq` は収束域で述べている。したがって [GlobalGroup](../RamifiedSiegelSeries/GlobalGroup.lean) の `domain n` は

$$
\Re s>(n+1)/2
$$

となる。`sharp_cosets_absolute_iff` は任意の実シンプレクティック行列 $g$ に対する必要十分条件である。`series_hasSum_iff` と [classical_hasSum_iff](../RamifiedSiegelSeries/GlobalSiegelClassical.lean) は、定義級数が既存の `series` の値に収束する条件を `HasSum` で与える。これにより発散域での `tsum` の既定値に依存しない。

## 2. 格子と行列対の役割

公開する行列表示は [CoprimePair.Classes](../RamifiedSiegelSeries/GlobalSharpMatrixPair.lean) を添字にしている。`coprimeMinors_iff` により原始性は $(C\ D)$ が整数の右逆行列を持つことと同値で、階数 $n$ も従う。原始等方フレームを整数シンプレクティック行列に補うと、その下半分を取る写像が

$$
P(\mathbf Z)\backslash\mathrm{Sp}_{2n}(\mathbf Z)
\ \simeq\ \mathcal P_n
$$

を与える。これが `CoprimePair.cosetEquiv` である。$n\ge 2$ で商を取らずに行列対を全部足すと、例えば $(0,U)$ だけで絶対値 1 の項が無限個ある。

内部では行が張る原始 Lagrange 格子を順序付き最大小行列式の列 $v$ で扱う。行基底の変更は $v$ に $\det U=\pm 1$ を掛ける。向きを残す `oriented n` では正次数の各剰余類が二度現れる。[向きと剰余類の比較](../RamifiedSiegelSeries/GlobalSharpCoset.lean)でこれを処理し、Hecke 作用、飽和、符号つき重みの既存の証明と共通の表示を使う。

任意の正定値形式 $H$ について $h_H(v)=v^tHv$ とする。$H$ が $g$ に付随する `metric g` なら、順序付きで列を選ぶため $h_H(v)=n!V(\gamma,g)$ となる。`sharp_height_iff` は $\sum_v h_H(v)^{-a}$ の収束条件が $2a>n+1$ であることを示す。

## 3. 十分性を与える数え上げ

### 有界な対称行列で覆う

$\delta(\gamma)=\det D$ とする。$\delta(\gamma t)$ は $v(\gamma)$ の整数線形形式である。これらの生成する加群は有限生成なので、有限個の $t$ で生成できる。その中で $|\delta(\gamma t)|$ が最大のものを選ぶ。全て零なら $t=\gamma^{-1}$ による値 1 も零になり、矛盾する。

選んだ $\gamma t$ の下半分を改めて $(C,D)$ と書く。$R=D^{-1}C$ は対称な有理行列である。右から上三角のシンプレクティック行列を掛けると

$$
\det(D+Cxx^t)=\det D\,(1+x^tRx)
$$

を得る。$x=e_i\pm e_j$ を代入して差を取ると各成分を読み取れる。選択肢が有限個なので、生成元による線形結合の係数と最大性から一様な整数 $B$ で $|R_{ij}|\le B$ とできる。[Chart.cover](../RamifiedSiegelSeries/GlobalSharpCover.lean) はこの有限被覆を与える。

### 分母格子を二重に数えない

[Chart.graph_index](../RamifiedSiegelSeries/GlobalSharpIndex.lean) で

$$
\Lambda_R=\{x\in\mathbf Z^n:xR\in\mathbf Z^n\}
=\mathbf Z^nD,\qquad m=[\mathbf Z^n:\Lambda_R]=|\det D|
$$

を示す。逆向きの包含には、上半分を $(A,B')$ と書いたときの $D^{-1}=A^t-R(B')^t$ を使う。

$\Lambda_R$ ごとに Smith 基底 $b_j$ を固定し、$\Lambda_R$ の基底を $d_j b_j$ と取る。$d_j>0$ で $\prod_jd_j=m$ である。$R$ の第 $i$ 行と $b_j$ の内積の小数部分を $r_{ij}$ とする。対称性から $d_jr_{ij}$ は整数で、第 $j$ 列の各成分は高々 $d_j$ 通りしかない。ここで

$$
x\in\Lambda_R\quad\Longleftrightarrow\quad
\sum_i x_i r_{ij}\in\mathbf Z\quad(\text{全ての } j)
$$

なので、この記録から格子自体が復元できる。従って固定しておいた基底も復元でき、各成分の整数部分を追加すれば $R$ が決まる。同じ Smith 係数列に対する行列数は高々 $(2B+1)^{n^2}m^n$ である。[denType_count](../RamifiedSiegelSeries/GlobalSharpCount.lean) の要点は、これに格子の個数をもう一度掛けずに済むことにある。

選んだ $t$、$\det D$ の符号、$R$ から向き付きの $v$ が決まり、$m^2\ll_H h_H(v)$ である。[Smith 係数による総和](../RamifiedSiegelSeries/GlobalSharpSum.lean)と [sharp_sufficient](../RamifiedSiegelSeries/GlobalSharpUpper.lean) は、定数倍を除き

$$
\sum_{d_1,\ldots,d_n\ge 1}(d_1\cdots d_n)^{n-2a}
=\left(\sum_{d\ge 1}d^{n-2a}\right)^n
$$

で上から抑える。右辺は $2a>n+1$ なら収束する。

## 4. 境界を含む必要性

各素数 $p$ に対し $1\le c<p$ と $w=(1,x_2,\ldots,x_n)^t$、$0\le x_j<p$ を選び、$B\equiv cww^t\bmod p$ の各成分を $0$ 以上 $p$ 未満に取る。[素数ごとの構成](../RamifiedSiegelSeries/GlobalSharpLowerChart.lean)は $\det C=p$、$CB=pD$ を満たす対を与える。

$\operatorname{adj}(C)D=B$ なので、最大小行列式に $p$ と $B_{11}=c$ が現れ、原始性が従う。列を 1 本入れ替えた小行列式から $B$ 全体が復元できる。その第 1 行から $c,w$ が分かるので、各 $p$ で $(p-1)p^{n-1}$ 個の異なる項が得られる。[小行列式の評価](../RamifiedSiegelSeries/GlobalSharpLowerFrame.lean)は全座標の絶対値を $n!p$ 以下に抑える。

$v/p$ は 1 つの座標が 1 であるコンパクト集合に入る。従って固定した $a\in\mathbf R$ に対し $h_H(v)^{-a}\gg_{H,a} p^{-2a}$ である。$2a\le n+1$ なら各素数からの寄与は

$$
(p-1)p^{n-1}p^{-2a}\ \ge\ \frac{1}{2p}
$$

の定数倍以上になる。素数の逆数和の発散から [sharp_necessary](../RamifiedSiegelSeries/GlobalSharpLower.lean) を得る。

## 5. 拡張と適用範囲

- [原始性を外した和](../RamifiedSiegelSeries/GlobalSharpAll.lean)でも、階数 $n$、等方性、基底変換による商を保てば同じ必要十分条件が成り立つ。`allDenominator_factor` は飽和後の分母に格子指数を掛ける式である。飽和と[有限指数部分格子の数え上げ](../RamifiedSiegelSeries/GlobalSharpSub.lean)が十分性を、原始対の部分和が必要性を与える。
- [sharp_cusp_absolute_iff](../RamifiedSiegelSeries/GlobalSharpCusp.lean) は任意の有限指数部分群 $\Gamma$ の各 $P(\mathbf Z)w\Gamma$ に限っても同じ境界を与える。有限個の右移動で全体を覆い、各移動による高さを比較する。
- [normal_matrix](../RamifiedSiegelSeries/GlobalSharpCompact.lean) は $Z$ のコンパクト集合と $n+1<a\le\Re u\le b$ の直積上で共通の可和な優級数を与える。$\Im u$ に制限はない。
- [重み付き級数](../RamifiedSiegelSeries/GlobalSpherical.lean)は絶対値 1 以下の固定した重みを許し、$\Re s>(n+1)/2$ で絶対収束し、$s$ について正則である。任意の重みへの必要性は、零からなる重みを考えると成り立たない。
- [次数 2](GlobalDegreeTwo-ja.md) の二次関係による十分性と収束域は一致する。絶対収束域の外での有理型接続や函数等式は別の問題である。

リポジトリのルートで `python3 scripts/verify.py` を実行すると全体をビルドし、各宣言の公理依存と証明の出力を監査して、`con-leche --verified` で独立に再検証する。
