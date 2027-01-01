# 分岐 Siegel 級数が生成する加群の決定

[Watanabe, *On the calculation of the ramified Siegel series*](https://doi.org/10.1007/s40993-026-00708-3) の標準切断の規格化を使う。記号は [arXiv 版の Proposition 2.1 と Definition 2.1](https://arxiv.org/pdf/2302.04429v2) を参照。以下で形式化したのは、添字 $B$ を動かして得られる多項式の組が生成する加群についての定理である。

## 主定理

$\mathfrak o$ は離散付値環、$F$ はその分数体、$\pi$ は素元、$q$ は剰余体の位数とし、$2\in\mathfrak o^\times$ とする。加法指標 $\psi$ の導手は $\mathfrak o$ とする。$\chi$ は単数上で剰余体の非自明な二次指標を誘導し、$\chi(\pi)^2=1$ を満たす乗法指標とする。$\varepsilon=\chi(-1)$ とおく。原稿の $\chi(x)=(\pi,x)_F$ は $\chi(\pi)=\varepsilon$ の場合にあたる。

$T=q^{-s}$、$A=\mathbb C[T]$ とおく。$B$ は $\mathfrak o$ 上の対称行列で $\det B\ne0$ を満たすもの全体を動く。行列式が単数である必要はない。標準切断の順に並べた組を

$$
 P_B(T,Y)=\sum_{t=0}^{n} S_t(B;T)Y^{n-t},\qquad
 \mathcal M_n=\sum_B A P_B(T,Y)
$$

と書く。$P=\sum_{t=0}^n P_t(T)Y^{n-t}$ について次が成り立つ。

$$
\begin{aligned}
 P\in\mathcal M_n
 \quad\Longleftrightarrow\quad &
 T^{n-t}\mid P_t(T)\quad(0\le t\le n),\\
 & H_r(Y)\mid P(\delta q^{-r},Y)
 \quad(r>0,\ 2r<n,\ \delta=\pm1),\\
 H_r(Y)&=\prod_{a=0}^{r-1}(Y^2-\varepsilon q^{2a+1}).
\end{aligned}
$$

$\mathbb C[T,T^{-1}]$ 上では後者だけが必要十分になる。$P$ の展開に使う有限個の対角行列 $B_i$ と係数 $a_i(T)$ は全成分に共通である。これは各 $t$ ごとに独立に生成イデアルを求める問題より強い。

### Lean での入口

以下の名前は、特記しない限り *RamifiedSiegelSeries.Local.SiegelModule.Datum* の中にある。

| 定理 | 内容 |
| --- | --- |
| [ramified_siegel_polynomial](../RamifiedSiegelSeries/ModuleGeneration.lean) | $A[Y]$ 内の部分加群としての必要十分条件。外側の次数が $n$ 以下という条件も含む。 |
| [ramified_siegel_module](../RamifiedSiegelSeries/ModuleGeneration.lean) | $A^{n+1}$ における同じ判定。添字は $t=0,\ldots,n$。 |
| [finite_diagonal_expansion](../RamifiedSiegelSeries/ModuleGeneration.lean) | $N$、$a_i$、対角成分の付値と単数を一度選び、すべての $t$ について実際の Jacquet 多項式の有限和で表せることと同値。 |
| [ramified_siegel_laurent](../RamifiedSiegelSeries/ModuleGeneration.lean) | LaurentPolynomial を係数環とした部分加群を決定。 |
| [ramified_siegel_integral](../RamifiedSiegelSeries/ModuleIntegral.lean) | 収束域の積分で直接指定した生成集合に対する判定。 |
| [Local.PadicModel.ramified_siegel_module](../RamifiedSiegelSeries/ModuleIntegral.lean) | 任意の奇素数 $p$ について $\mathbb Q_p$、$\varepsilon=(\frac{-1}{p})$ に特殊化。 |

[Criterion](../RamifiedSiegelSeries/ModuleDescentConditions.lean) の内側の多項式変数は $T$、外側の変数は $Y$。評価写像を係数に適用してから $Y$ の多項式として整除を判定する。[LaurentCriterion](../RamifiedSiegelSeries/ModuleLaurent.lean) では評価点を $\mathbb C^\times$ に取る。

## 定義と規格化の照合

1. [Datum](../RamifiedSiegelSeries/ModuleRows.lean) は素元、指標、各次数の平行移動不変な測度と $\operatorname{vol}(\operatorname{Sym}_n(\mathfrak o))=1$ をまとめる。消滅条件、生成関係、求める加群の構造は仮定していない。帰納法で次数を変える間も指標は固定する。
2. [integralForms](../RamifiedSiegelSeries/ModuleIntegral.lean) は $\Re(s)>n(n+1)/2$ という十分な収束域で可積分性と積分値の両方を要求する。切断の引数は $s-(n+1)/2$ である。[centered_shift](../RamifiedSiegelSeries/Uncentered.lean) がこのずれを取り除く。[bigCell](../RamifiedSiegelSeries/Section.lean) は下段が $(I,X)$、上段が $(0,-I)$ の行列である。[siegelIntegrand](../RamifiedSiegelSeries/HaarIntegral.lean) と [pair_trace](../RamifiedSiegelSeries/SiegelEquation.lean) により加法指標は $\psi(-\mathrm{tr}(BX))$ となる。
3. [siegelSeries_integral](../RamifiedSiegelSeries/CenteredEquation.lean) と無限個の相異なる点 $q^{-j}$ での多項式の一致を使って integralForms_eq を得る。例外点はこの収束域の外にあり得るため、そこでの評価には多項式を用いる。すべての $s$ で積分が絶対収束するとの仮定は置いていない。
4. [PadicModel.moduleDatum](../RamifiedSiegelSeries/ModulePadic.lean) は各奇素数に対する具体的なデータを与える。$-p$ で値が $1$ になるように指標を延長すると $\chi(p)=\chi(-1)$ となる。さらに [moduleDatum_hilbert](../RamifiedSiegelSeries/ModuleIntegral.lean) は任意の $x\ne0$ でこれが二次曲線の可解性から定義した $(p,x)_p$ に一致することを証明している。

## 証明と、原稿で注意を要する箇所

### 1. 一般の添字と最低次数

[uncenteredSeries_diagonal](../RamifiedSiegelSeries/ModuleFactorCongruence.lean) では $h=v_\pi(\det B)$ として $\mathfrak o/\pi^{h+1}$ 上で合同対角化する。この環は一般に体ではないが、行列式はまだ零でない。変換行列の行列式は単数なので、全対角成分が非零のまま残る。それぞれを $\pi^{a_i}c_i$、$a_i\le h$、$c_i\in\mathfrak o^\times$ と持ち上げる。元の行列にも持ち上げた対角行列にも同じレベルで安定化公式が使える。したがって **全 $s,t$ に共通の対角添字** が取れる。[existsUnique_form と forms_eq](../RamifiedSiegelSeries/ModuleForms.lean) は多項式の一意性と生成集合の一致を与える。この議論で必要なのは級数の一致であり、持ち上げた行列が元の行列に整合同であることまでは主張しない。

既存の [jacquetPolynomial_bounds](../RamifiedSiegelSeries/PartitionCoefficients.lean) から $T^{n-t}\mid S_t$、[siegelSeries_last](../RamifiedSiegelSeries/MatrixLimitEquation.lean) から $S_n=1$ を得る。$t=n$ が $Y$ の定数項である。[ModuleRows](../RamifiedSiegelSeries/ModuleRows.lean) では成分を $t>n$ で零に延長する。同じ列を次数 $n+1$ で読む操作が $Y$ 倍に一致する。

### 2. 例外点での消滅

$G$ は剰余体上の二次 Gauss 和である。コードでは rankOneGauss の引数を $-1$ とするので、和の中の加法指標の符号は正になる。[gauss_sq](../RamifiedSiegelSeries/SectionGauss.lean) により $G^2=\varepsilon q$。各 $a<r$ に対して $Y=\pm Gq^a$ を調べる。この $2r$ 点は相異なり、いずれも零でない。

[ModuleVanishPivot](../RamifiedSiegelSeries/ModuleVanishPivot.lean) で用いる二次形式は、単数 $u,v$ と双曲平面 $\mathbb H=\langle 1,-1\rangle$ による

$$
 \langle u,\pi v\rangle\ \perp\
 (\pi\mathbb H)^a\ \perp\ \mathbb H^{r-a-1}.
$$

$T=\delta q^{-r}$ とすると、$\chi(v)$ により $Y$ の符号を決め、$\chi(u)=\delta\chi(\pi)^{-1}\chi(v)$ とする。この選択で二つの符号を独立に実現できる。深さ $d>0$ の一変数で普通の双曲平面が与える因子は $q^{-d}$、$\pi$ 倍した平面の因子は $q^{1-d}$。これが $q^a$ の由来である。

[ModuleVanishCount](../RamifiedSiegelSeries/ModuleVanishCount.lean) では有限 Fourier 直交性を適用し、$2r$ 本のベクトルから作る Gram 行列の条件に帰着させる。$2r<n$ なら行列式は交代多重線形性により零である。有限商環に体上の階数論をそのまま適用する必要はない。極化行列について $(B+B^{\mathsf t})X=\pi^h I_n$ が成立するなら、レベル $hn+1$ で $\pi^{hn}\ne0$ なので矛盾する。$B$ が剰余体上で退化していてもこの議論は成立する。

[jacquetPolynomial_vanish](../RamifiedSiegelSeries/ModuleVanish.lean) と [vanish_iff_divisible](../RamifiedSiegelSeries/ModuleDescentConditions.lean) により、この消滅は $H_r$ の整除となる。$2r=n$ は行列式の議論が止まる境界であり、後述の十分性でも条件を課していない。

### 3. 指数差分と単数の符号差分

$m=n-1$ とし、$C=\operatorname{diag}(\pi^{a_i}c_i)$ に成分 $\pi^e v$ を加える。$s_A=\sum_i a_i$、$\ell_d=\#\{i:d-a_i\text{ が奇数}\}$ とする。$d\ge\max_i a_i$ なら $\ell_d+s_A\equiv md\bmod 2$。

- $m$ が奇数、または $s_A$ が偶数なら、$\ell_{e+1}$ が偶数になる十分大きな $e$ を選べる。指数を固定して単数の二次指標を反転させる。[siegel_sign_step](../RamifiedSiegelSeries/ModuleFactor.lean) により、差は非零定数と $T^{e+1}YP_C$ の積となる。$T$ を可逆にすれば $YP_C$ が得られる。
- $m$ が偶数で $s_A$ が奇数なら、すべての十分大きな $d$ で $\ell_d$ が奇数である。既存の [siegel_one_step](../RamifiedSiegelSeries/ExplicitDifference.lean) を連続する二つの指数で使う。コードの深さ因子 $M_d$ は、原稿の $A_d$ に $q^d$ を掛けた規格化であり、$M_{d+2}=q^{m+2}T^2M_d$ を満たす。したがって

$$
 (M_d-q^{-1}M_{d+1})+q^{-1}(M_{d+1}-q^{-1}M_{d+2})
   = M_d(1-q^mT^2).
$$

ここで $M_d$ は非零単項式である。$T$ の冪を除くと $(1-q^mT^2)YP_C$ が残る。$1-q^mT^2$ を Laurent 環の単元として消去することはできない。[ModuleSteps](../RamifiedSiegelSeries/ModuleSteps.lean) の sign_sat と wall_sat がこの区別を記録する。

### 4. 偶数から奇数への帰納と境界

$P-P(T,0)P_B=YQ$ とする。$H_r(0)\ne0$ から、もとの例外点での消滅は $Q$ に移る。$m$ が奇数なら符号差分で帰納法が閉じる。$m=2k>0$ の場合は $C=I_m$ を選ぶ。このとき $s_A=0$ なので $YP_C$ 自身が $T$ の逆元を許した加群に属する。

$T=\pm q^{-k}$ において $Q-Q(T,0)P_C$ は次数が高々 $2k$ で、相異なる $2k$ 個の根に加えて $Y=0$ でも消える。よって零多項式である。両符号を使った結果、全係数が $1-q^{2k}T^2$ で割れる。これまでの例外点ではこの因子は非零であり、商にも必要な条件が残る。[descent](../RamifiedSiegelSeries/ModuleDescent.lean) はこれを用いて、ある $b\ge0$ に対し $T^bP\in\mathcal M_n$ を示す。$m=0$ も別途扱っており、$r=0$ での余計な整除は課さない。

### 5. 原点での生成と貼り合わせ

原稿の有限 Fourier 反転を使う証明では、$T^dY^d$ の係数が剰余体上の階数 $d$ の集合に台を持つ非零関数の Fourier 変換である点が重要になる。独立性には変換の可逆性だけでなく、すべての剰余類が非退化な添字に持ち上がることも必要である。対称な持ち上げ $B_0$ に対して $\det(B_0+xI)$ はモニックであり、無限集合 $\pi\mathfrak o$ の中で根を避けられる。

Lean では既存の一段差公式の仮定 $a_i\le e+1$ を活用して、次の直接証明に置き換えた。$\mathcal M_n^{01}$ は付値がすべて $0$ または $1$ の対角添字だけから生成する部分加群とする。

$$
 (\mathcal M_n^{01})_{(T)}
 = \bigoplus_{d=0}^{n}\mathbb C[T]_{(T)}\,T^dY^d.
$$

$e=0$ の一段差では、追加する成分の付値は $0,1$ の範囲に収まる。差分の係数は $T(c+c'T)$ という形であり、$c\ne0$ がどちらの偶奇でも成立する。したがって原点では $TYP_C$ を生成できる。$Y$ の定数項を $P_B(T,0)=1$ の行で消すと、残りは $TY$ で割れ、商は一つ低い次数の最低次数条件を満たす。[generate_origin](../RamifiedSiegelSeries/ModuleGeneration.lean) はこの帰納法を使って $L(0)\ne0$、$LP\in\mathcal M_n^{01}$ となる多項式 $L$ を得る。

最後に $T^b$ と $L$ は互いに素なので、[mem_of_both](../RamifiedSiegelSeries/ModuleOrigin.lean) で Bézout の等式を用いて $P\in\mathcal M_n$ を得る。[Laurent 版](../RamifiedSiegelSeries/ModuleLaurent.lean) では全成分に**同じ**十分大きい $T$ の冪を掛け、分母を払うと同時に原点の最低次数条件を満たすようにする。

## 小さい次数での確認

- $n=1,2$ では例外点の条件は空である。例えば多項式 $1$ は $\mathcal M_2$ に属する。$2r=n=2$ まで条件に入れるとこの例が失われる。
- $n=3$ では $H_1(Y)=Y^2-\varepsilon q$ で割った剰余の定数項と一次の係数から、$1-q^2T^2$ が $P_3+\varepsilon qP_1$ と $P_2+\varepsilon qP_0$ の両方を割る。特に $P=P_B$ なら $S_3=1$ なので $S_1(B;\pm q^{-1})=-\varepsilon/q$。
- 原点における**値**は $S_n=1$ と他の成分の零だけである。原点での**局所加群**の記述は各成分の消滅次数も含んでいる。

## 検証方法と範囲

リポジトリのルートで以下を実行する。

~~~sh
lake build RamifiedSiegelSeries.ModuleIntegral
python3 scripts/verify.py
~~~

後者は固定した依存先を照合し、全モジュールを読み込み、各宣言の推移的な公理を監査し、証明本体を含む依存関係をエクスポートして con-leche で再検証する。主定理、有限和版、積分版、奇素数への特殊化は必須の検査対象に入れている。

対象は原稿 Theorem 1 の多項式版と Laurent 版である。ここで扱うのは非自明な分岐二次指標と奇剰余標数の場合である。[明示的基底・Smith 標準形・特殊化の次元](ModuleStructure-ja.md) では、この判定定理から基底、商加群、評価像および抽象的なファイバーの次元を導く。
