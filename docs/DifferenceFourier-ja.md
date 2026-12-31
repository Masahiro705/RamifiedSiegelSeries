# 差分公式、最高次係数、有限 Fourier 変換

研究ノート『分岐 Siegel 級数の差分公式と絡作用素のスペクトル』および挿入法の補遺に対応する Lean の案内。すべての名前の先頭に `RamifiedSiegelSeries.` を補う。節番号は本編に従い、補遺のものは個別に明記する。

## まず確認する定理

| 知りたいこと | 定理 |
| --- | --- |
| 最後の基本因子を二つ上げた差 | [Local.siegel_two_step](../RamifiedSiegelSeries/ExplicitDifference.lean) |
| 対角入力から任意の階数の級数を求める | [Local.siegel_recursive](../RamifiedSiegelSeries/RankPolynomial.lean) |
| 次数上界に到達しない必要十分条件 | [Local.siegel_degree_classification](../RamifiedSiegelSeries/DegreeClassification.lean) |
| 補遺 (9.2) の最大深さにある添字の個数別の和 | [Insertion.Peak.merge_sum](../RamifiedSiegelSeries/MergeSum.lean) |
| 指数を中心化した局所函数等式 | [Local.siegel_scalar_equation](../RamifiedSiegelSeries/ExplicitEquation.lean) |
| 極空間の相互位置とその個数 | [FiniteFourier.pair_orbit_iff](../RamifiedSiegelSeries/WittOrbit.lean)、[FiniteFourier.refined_product](../RamifiedSiegelSeries/Valency.lean) |
| 局所絡積分から有限行列への極限 | [FiniteFourier.local_limit](../RamifiedSiegelSeries/FourierLimit.lean) |
| 圧縮 Fourier 変換の特性多項式とノルム | [FiniteFourier.compression_spectrum](../RamifiedSiegelSeries/FiniteFourierProjector.lean) |

## 1. 局所積分からの差分と再帰

整数環 $O$ を離散付値環、$F$ をその分数体、$\pi$ を素元とする。剰余体の位数 $q$ は有限、$2$ は単数とする。加法指標 $\psi$ の導手は $O$、対称行列の整数格子の体積は 1 とする。乗法指標 $\omega$ の単数上の制限は非自明な分岐二次指標である。二段差の簡約には $\omega(\pi)^2=1$ も使う。一般の測度に課す不変性・可測性は各定理の仮定に明記した。

$\sigma=s+(n+1)/2$ を行列式の指数、$T=q^{-\sigma}$ とする。`Local.uncenteredSeries` は既存の安定化した Jacquet 積分をこの指数で表す。次数を下げる際に $\sigma$ を固定する。以下、$C=\operatorname{diag}(\pi^{a_i}\alpha_i)_{i<m}$、$B_e=\operatorname{diag}(\pi^e\alpha,C)$ と書く。局所計算では可変成分を先頭に置く。座標置換には `Local.periodSum_reorder` が使える。

$$
 S_{m+1,t}(B_{e+2},\sigma)-S_{m+1,t}(B_e,\sigma)
    = c_e(T)\,S_{m,t}(C,\sigma),\qquad 0\le t\le m .
$$

- [BorderSum](../RamifiedSiegelSeries/BorderSum.lean) と [ShearAverage](../RamifiedSiegelSeries/ShearAverage.lean) は有限剰余環上で縁の変数を分離し、指標平均で不要な項を消す。[Difference](../RamifiedSiegelSeries/Difference.lean) が安定化した級数へ移す。
- [QuadraticAverage](../RamifiedSiegelSeries/QuadraticAverage.lean) から [DifferenceStep](../RamifiedSiegelSeries/DifferenceStep.lean) までで二次平均、単数指標和、深い層の消滅を示す。一段差の二層を二回重ねると、二段差の三層になる。
- 一段差 $e\to e+1$ は全 $a_i\le e+1$、二段差 $e\to e+2$ は全 $a_i\le e$ で成立する。どちらも等号を許す。$c_e$ は [Insertion.coefficient](../RamifiedSiegelSeries/InsertionDifference.lean) を両証明で共有する。$t=n$ は `Local.siegelSeries_last` で定数 1 である。

$z^2=q$、$G=$ `rankOneGauss hψ ω (-1)`、$v_i=\omega(-\alpha_i)$、$R=\omega(\pi)^{-1}TY$ と置く。単数型の初期値 [Local.siegel_unit_product](../RamifiedSiegelSeries/UnitProduct.lean) は

$$
 \sum_{t=0}^n Y^{n-t} S_{n,t}
 =
 \prod_{0\le j<\lfloor n/2\rfloor}
   \bigl(1-(G^{2j+1}R)^2\bigr)
 \begin{cases}
  1+G^n R\prod_i v_i & n\text{ が奇数},\\
  1 & n\text{ が偶数}.
 \end{cases}
$$

`Local.rankPolynomial` は最大指数を一つ選び、指数を一つ下げた項と、座標を削除して一段差の係数と $Y$ を掛けた項を足す。各経路の再帰の深さは $\sum_i a_i$ 以下である。`Local.siegel_rank_polynomial` がこの多項式と上の母関数の一致を示す。$Y$ は階数を記録する変数であり、次の次数評価では $T$ に関する多項式を扱う。複素数を使う非計算的定義なので、この定理だけで数値計算用の実行ファイルが得られるわけではない。

## 2. どのときに次数が落ちるか

添字は 0 始まりとし、$a_0\le\cdots\le a_{n-1}$、$0\le t<n$ とする。`Local.siegel_degree_classification` は $S_{n,t}=P(q^{-\sigma})$ を全ての複素数 $\sigma$ で満たす同じ $P$ について

$$
 T^{n-t}\mid P,\qquad
 \deg P\le D=\sum_{i=t}^{n-1}(a_i+1)
$$

と次数低下の判定を同時に与える。$e=a_t$ の値が連続する区間を $[b,b+d)$ とし、

$$
 k=b+d-t,\qquad
 w=\#\{i<b:e+1-a_i\ \text{が奇数}\}
$$

とする。`cutStart`、`cutLength` が $b,d$ を入力から定める。$T^D$ の係数が 0 となるのは、次のいずれかが成立するとき、かつそのときに限る。

1. $w,d$ がともに偶数で $k$ が奇数。
2. $w$ が奇数、$4\mid d$、$k=d/2$ かつ $\prod_{i=b}^{b+d-1}v_i=-1$。

例えば $a=(0,2,2,2,2)$、$t=3$ なら $D=6$、$b=1$、$d=4$、$k=2$、$w=1$ となる。最後の 4 単数の積の指標が $-1$ のときに限り $T^6$ の係数が消える。判定に必要なのはこの符号一つで、低次の係数を求める必要はない。

第 2 条件では $d$ が偶数なので単数の前の負号は積から消える。Lean では零多項式にも `natDegree` を用いる。ここでは $D>0$ が証明され、零多項式も判定に含まれる。

[MarkedPeak](../RamifiedSiegelSeries/MarkedPeak.lean) は正の最大指数が重複する場合に、下げた座標を後ろに残したまま一段差を反復する。削除した右端の寄与が、一次因子の積に新しい一次因子を掛けたときの係数漸化式に一致する。[MarkedUnit](../RamifiedSiegelSeries/MarkedUnit.lean) は $e=0$ を初期値から扱う。[MarkedHigher](../RamifiedSiegelSeries/MarkedHigher.lean) で $e$ より大きい指数を順に戻す。このとき一段差の最高次係数は非零で、下げた側の次数は上界より小さい。したがって消滅判定は保たれる。

[SharpDegree](../RamifiedSiegelSeries/SharpDegree.lean) には任意の閾値 $c$ での評価 $(c+1)(n-t)+\sum_i\max(a_i-c,0)$ もある。[ExactDegree](../RamifiedSiegelSeries/ExactDegree.lean) では指数を降順に取り、厳密な切れ目または $t=0$ での等号を別に証明した。

## 3. 分割和による別証明と合流

[Insertion](../RamifiedSiegelSeries/Insertion.lean) の `Config` は対合とラベル関数の組である。ラベルの非空なファイバーを順に読むと順序付き分割になる。非負の部分では使用ラベルを隙間なく詰め、負の部分では深さを保持する。`Admissible` が対合との両立、末尾の大きさ、深さの上限を指定する。

- `admissible_ins` と `delete_last` が固定点の挿入と削除を扱う。最大深さが一致すると、既存ブロックに合流する。挿入位置の重複度を掛ける必要はない。
- [InsertionWeights](../RamifiedSiegelSeries/InsertionWeights.lean) で各配置の重みを定め、`Insertion.one_step`、`Insertion.two_step` が有限和としての差分公式を証明する。
- 最大指数 $E$、最大深さ $E+1$ にある添字数 $p$ を固定する。補遺 (9.2) の `Insertion.Peak.merge_sum` は、その部分和を $q^{-E\binom p2}T^{p(E+1)}$、一次因子の積の $p$ 次係数、次元を $p$ だけ下げた深さ $\le E$ の打切り和の積に分解する。$p=0$ を含む。正の $p$ では `merge_coeff_zero_iff` が係数だけの判定、`merge_sum_zero_iff` が $T\ne0$ で打切り和の零も含めた判定を与える。
- [Insertion.Peak.coeff_zero_iff](../RamifiedSiegelSeries/InsertionPeakCriterion.lean) は分割和の次数上界で同じ二条件を導く。局所積分と共有する代数部分は [Insertion.Cancellation.run_iff](../RamifiedSiegelSeries/InsertionCancellationProduct.lean) である。

差分公式と相殺判定の二通りの導出は独立している。[全係数での比較](PartitionGunji-ja.md)では、非負部分の全質量、単数型初期値、同率最大の隣接交換を証明し、二つの差分公式から佐藤–廣中型分割和全体と局所 Jacquet 積分の一致を導いた。各軌道の体積を個別に計算する方法とは証明経路が異なる。

## 4. 終止和から局所函数等式へ

- [ChuVandermonde.chu_vandermonde](../RamifiedSiegelSeries/ChuVandermonde.lean) は (3.3) の両方の和を有限積の係数の二種類の Pascal 漸化式から導く。
- [Pfaff.cleared](../RamifiedSiegelSeries/Pfaff.lean) は $du=bc$ のもとで、二つの下側パラメータの分母を払った (3.6) を証明する。第二の積を逆順にして帰納法を使う。この形では下側の積の零も許す。[Pfaff.q_Pfaff_Saalschutz](../RamifiedSiegelSeries/PfaffQuotient.lean) は分母が消えないときの商の公式である。
- 第4〜9節の主結果は [全次数の行列と有限和](AllDegrees-ja.md) と [局所函数等式の証明](FunctionalEquation-ja.md) にまとめてある。四つの偶奇の場合の終止和、点対称性、三重対角作用素との可換性、局所行列との同定、固有基底、固有値の積表示を経て、非退化 Fourier 係数の函数等式に至る。

行列同定では、反転と端点による一意性から全成分を決定する。原稿中の Sears 変換の全形式、零列を評価する個々の二重和、対称行列ゼータ積分の補助公式をすべて単独の定理として移したわけではない。絶対収束についても、既存の局所積分の証明が使う十分な半平面と解析接続を利用しており、命題 2.3 の収束域の最適性は主張しない。

## 5. 極空間の幾何と価数

以下は主に `FiniteFourier` 名前空間にある。有限体 $K$ 上で対称双線形形式 $B$ が `SplitOdd B m` を満たすとする。これは $2\ne0$、非退化性、次元 $2m+1$、全等方的な $m$ 次元部分空間の存在を含む。[standard_split](../RamifiedSiegelSeries/FourierExpansionModel.lean) は $Q(x,z,y)=2x\cdot y+z^2$ の極形式でこの仮定を満たす。

| 本編 | Lean で確認できること |
| --- | --- |
| 補題 10.1 | [witt_extension](../RamifiedSiegelSeries/WittExtension.lean) は退化した部分空間上の等長埋込みも全空間へ延長する。根基のベクトルに相手を加え、非退化な段階で直交反射を使う。 |
| 命題 10.2 | [planes_card, null_stratum_card](../RamifiedSiegelSeries/FiniteFourierCounts.lean) が全等方部分空間と零 Gram 集合の階数層を数える。 |
| 命題 11.1 | [pair_orbit_iff](../RamifiedSiegelSeries/WittOrbit.lean) と [pairing_exists_iff](../RamifiedSiegelSeries/FiniteFourierRecursion.lean) が軌道の同値条件と可能な添字の範囲を与える。 |
| 定理 11.2 | [refined_step](../RamifiedSiegelSeries/ValencyRecursion.lean) と [valency_step](../RamifiedSiegelSeries/ValencyProduct.lean) が実際の個数と積表示に同じ漸化式を与え、[refined_product](../RamifiedSiegelSeries/Valency.lean) が一致を示す。 |
| (11.4)、(12.1)〜(12.3) | [multiplicity_sum, multiplicity_phi32, multiplicity_phi31](../RamifiedSiegelSeries/ValencyFormula.lean) は実際の部分空間の個数を和および終止級数で表す。 |

$\dim X=i,\ \dim Y=j$ とし、$k$ を $X,Y$ 間のペアリングの階数、$t=\dim(X\cap Y)$、$\ell=j-k-t$ とする。$Y$ の基底に独立なベクトルを一つ加えると、$k,t,\ell$ のうち一つだけが 1 増す。このため固定した $X$ から見た個数は三つの先行項から決まる。$k+t\le i,\ \ell\le m-i$ でその解は

$$
 q^{k(2m-i-t-\ell)-\binom{k}{2}+(i-k-t)\ell}
 {i\brack k}_q {i-k\brack t}_q D_{m-i}(\ell),
 \qquad
 D_M(\ell)=\prod_{r=0}^{\ell-1}\frac{q^{2(M-r)}-1}{q^{r+1}-1}.
$$

[ValencySeries](../RamifiedSiegelSeries/ValencySeries.lean) では級数を隣接項の比の有限積で定義した。順方向は $t=\max(0,j-k-(m-i))$ から開始する。逆方向の $\,{}_3\phi_1$ は $j\le i$ のときに $t=j-k$ から開始する。順序交換のための二重計数は `pair_reciprocity` にある。

## 6. 圧縮 Fourier 変換と絡積分の極限

[Heisenberg](../RamifiedSiegelSeries/Heisenberg.lean) は群演算、Schrödinger 作用の合成、変調による一点の抽出と既約性を扱う。[FourierInversion](../RamifiedSiegelSeries/FourierInversion.lean) は両向きの Fourier 反転と $(F_+D)^3=\gamma^n$ を証明する。[FourierCovariance](../RamifiedSiegelSeries/FourierCovariance.lean) にはユニポテント、Levi、Fourier の各作用の共変性、[WeilPhase](../RamifiedSiegelSeries/WeilPhase.lean) には標準空間での $\gamma^2=\eta(-1)$ がある。任意の既約模型の一意性、シンプレクティック群全体での線形化、三公式の導出、および圧縮時に残る位相は [有限 Stone–von Neumann 定理から Weil 表現へ](Weil-ja.md) にまとめた。

$P_N$ は対称行列上の平均、$F_-$ は負符号で $q^{-(2m+1)n/2}$ を掛けた Fourier 変換とする。[projector_apply](../RamifiedSiegelSeries/FiniteFourierProjector.lean) は $P_N$ が零 Gram 集合への切出しであることを示す。[rankLift_iff](../RamifiedSiegelSeries/RankOrbits.lean) はこの集合に台を持つ直交群・右変数変換不変な関数を、階数 $0,\ldots,\min(m,n)$ ごとの値で一意に表す。右作用は通常の変数変換であり、Levi 作用の指標はここに含めない。

[surjection_sum](../RamifiedSiegelSeries/FiniteFourier.lean) は全射行列の Fourier 和を計算する。この和と価数から得た $C$ は `compression_intertwines` により、実際の $P_NF_-P_N$ の階数空間上の行列になる。

$$
 W_{ir}=q^{-(m+1/2)r}\frac{{r\brack i}_q}{{n\brack i}_q},
 \qquad CW=WH,\qquad
 H=\zeta^{-n}\Delta(\zeta)M_\infty^{\,t}\Delta(\zeta)^{-1}.
$$

ここで $\zeta=\sqrt q\,\beta$、$\Delta(\zeta)_{ii}=\zeta^i$、$M_\infty$ は $\operatorname{Re}s\to+\infty$ での局所絡作用素の行列の極限である。

1. [C_mul_W](../RamifiedSiegelSeries/FiniteFourierComparison.lean) は有限体上の和から $CW=WH$ を導く。[H_entry, H_zero](../RamifiedSiegelSeries/AtInfinityEntries.lean) は $H$ の成分と台を決める。
2. [intertwiningMatrix_limit](../RamifiedSiegelSeries/AtInfinity.lean) は局所積分の各成分の収束を示す。`FiniteFourier.local_limit` は剰余体と $K$ の濃度を合わせ、対角変換を施した転置行列に左から $W$ を掛けたものが $CW$ に収束することを直接述べる。
3. $n\le m$ では [C_from_M](../RamifiedSiegelSeries/AtInfinityComparison.lean) が正方行列 $W$ による基底変換を与える。$m<n$ では [AtInfinitySpectrum](../RamifiedSiegelSeries/AtInfinitySpectrum.lean) が長方形 $W$ の行空間を決める。

全ての $m,n$ で、重複度を含めた特性多項式は

$$
 \prod_{j=0}^{\min(m,n)}
 \left(X-(-1)^j q^{-n/2-j(n-j)}\right).
$$

[compression_spectrum](../RamifiedSiegelSeries/FiniteFourierProjector.lean) はこの式と、計数測度に関するノルム比の最大値が $q^{-n/2}$ であることを述べる。ノルムの対象は階数不変部分空間である。座標の内積には階数層の濃度による重みが付く。

## 検証

ルートの `RamifiedSiegelSeries.lean` が全モジュールを読み込む。再現手順は [README](../README.md#reproduction) を参照。`scripts/verify.py` は主要定理の存在に加え、環境から列挙した全ローカル宣言を調べ、依存する証明全体を `con-leche --verified` に渡す。
