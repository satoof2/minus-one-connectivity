# Connecting Three-Way Contingency Tables with −1 Relaxation<br>三元分割表の −1 緩和連結性

[English](#english) | [日本語](#日本語) | [References / 参考文献](#references--参考文献)

---

## English

This repository presents a constructive proof and a complete **Lean 4** formalization establishing that **any two nonnegative three-way contingency tables of arbitrary size $`I \times J \times K`$ sharing the same two-way margins can be connected by $`2 \times 2 \times 2`$ basic moves while keeping every intermediate cell count $`\ge -1`$**. In particular, this resolves **Conjecture 14 of Yoshida and Barnhill (2024; `arXiv:2205.07167`)** in the affirmative.

### Main Result

Consider three-way integer tables $`X = (X_{ijk})`$ of size $`I \times J \times K`$ ($`I, J, K \in \mathbb{N}`$) under the **no-three-way interaction model** without structural zeros, whose fiber is determined by the three two-way margins:

$$\sum_{i=1}^I X_{ijk}, \qquad \sum_{j=1}^J X_{ijk}, \qquad \sum_{k=1}^K X_{ijk}.$$

A **$`2 \times 2 \times 2`$ basic move** chooses two distinct indices along each axis — $`i \neq i'`$, $`j \neq j'`$, $`k \neq k'`$ — and adds $`\pm 1`$ with alternating signs to the eight cells of $`\{i, i'\} \times \{j, j'\} \times \{k, k'\}`$, preserving all two-way margins. While connecting nonnegative tables using *only nonnegative* intermediate tables requires Markov bases of arbitrarily high degree as $`I, J, K`$ grow (De Loera & Onn 2006), allowing intermediate cell counts to drop to $`-1`$ suffices for universal connectivity via basic moves alone:

> **Theorem 1 (General $`-1`$ Relaxation Connectivity).** For any $`I, J, K \in \mathbb{N}`$ and any two nonnegative integer tables $`X, Y \in \mathbb{Z}_{\ge 0}^{I \times J \times K}`$ with identical two-way margins along all three axes, there exists a finite sequence of $`2 \times 2 \times 2`$ basic moves from $`X`$ to $`Y`$ such that every intermediate table $`Z`$ satisfies $`Z_{ijk} \ge -1`$ for all $`(i, j, k)`$.

> **Corollary 2 (Resolution of Yoshida–Barnhill Conjecture 14).** For all $`I > 3, J > 3, K > 3`$, the $`2 \times 2 \times 2`$ basic moves connect every fiber $`\mathcal{F}_{A,b}`$ of the no-three-way interaction model within the $`-1`$-relaxed state space $`\bar{\mathcal{F}}_{A,b} = \{u \in \mathbb{Z}^{IJK} : Au = b,\ u \ge -\mathbf{1}\}`$.

**Background and sharpness:**
- Connectivity with $`-1`$ relaxation was previously known for $`2 \times J \times K`$ (Bunea & Besag 2000; Yoshida & Barnhill 2024, Theorem 13), $`3 \times 3 \times K`$ (Lee 2018), and $`3 \times 4 \times K`$ (Yoshida & Barnhill 2024, Proposition 11), leaving $`I, J, K \ge 4`$ open as Conjecture 14.
- The uniform lower bound $`-1`$ is **optimal** already for $`2 \times 3 \times 3`$ tables, where fibers contain isolated nonnegative tables admitting no nonnegative basic move.
- Multi-step interpolation is essential: there exist $`5 \times 5 \times 5`$ fibers ([`audit/example.json`](audit/example.json)) admitting **no single common signed intermediate table** $`Z \ge -1`$ within cellwise layer-transfer distance $`1`$ of both endpoints.

### Proof Overview

Full mathematical details are given in [`docs/proof.md`](docs/proof.md). The construction avoids enumerating Markov bases and proceeds in three stages:

1. **Zero-sum matrix rounding of cumulative layer differences:** Instead of rounding individual layers, we form the cumulative layer differences $`P_\ell = \sum_{k=1}^\ell (Y_k - X_k)`$ ($`0 \le \ell \le K`$, $`P_0 = P_K = 0`$) and round $`t P_\ell`$ ($`t \in [0, 1]`$) to integer matrices $`Q_\ell`$ preserving zero row and column sums with $`|Q_\ell - t P_\ell|_\infty < 1`$. Reconstructing $`Z_k = X_k + Q_k - Q_{k-1}`$ causes interior rounding errors to telescope over any contiguous block of layers $`[a, b]`$, leaving only two boundary errors of magnitude $`< 1`$ atop a nonnegative convex combination. Every contiguous layer sum is therefore an integer $`> -2`$, hence $`\ge -1`$; in particular, **both each single layer $`Z_k \ge -1`$ and each adjacent layer sum $`Z_k + Z_{k+1} \ge -1`$ hold simultaneously**.
2. **Midpoint transitions across rational threshold times:** Partitioning $`[0, 1]`$ at the finitely many rational times where entries of $`t P_\ell`$ hit integers ensures that consecutive grid states $`Q^{(s)}`$ and $`Q^{(s+1)}`$ are both valid roundings at the interval midpoint $`t^* = \frac{1}{2}(t_s + t_{s+1})`$. Replacing one boundary $`Q_\ell^{(s)} \to Q_\ell^{(s+1)}`$ at a time along directed simple alternating cycles keeps every inter-cycle state inside the midpoint rounding box.
3. **Safe chord splitting of long cycles:** An alternating simple cycle of length $`2m \ge 6`$ between two adjacent layers $`A, B`$ with $`A, B \ge -1`$ and $`A + B \ge -1`$ is split along a chord $`e`$ into two shorter cycles. Since $`A_e + B_e \ge -1`$ implies $`\max(A_e, B_e) \ge 0`$, executing first the sub-cycle that decrements a nonnegative chord entry preserves $`\ge -1`$ after every individual $`2 \times 2 \times 2`$ basic move.

### Lean 4 Formal Verification

The constructive proof and path generator are completely formalized in **Lean 4.19.0** ([`lean/`](lean/)) using only Lean's standard library (`Std`), with zero `sorry`s and no custom axioms. See [`docs/specification-audit.md`](docs/specification-audit.md) for a line-by-line audit comparing the Lean specification against Yoshida–Barnhill (2024).

Main theorems in [`lean/Connectivity.lean`](lean/Connectivity.lean):

```lean
theorem generate_replay {x y : Table I J K} (hx : Nonnegative x) (hy : Nonnegative y)
    (hm : SameMargins x y) : replay x (generate hx hy hm).val = some y

theorem conjecture14 (_hi : 3 < I) (_hj : 3 < J) (_hk : 3 < K)
    {x y : Table I J K} (hx : Nonnegative x) (hy : Nonnegative y) (hm : SameMargins x y) :
    ∃ ms, replay x ms = some y
```

To build and verify the axiom footprint from scratch:

```sh
cd lean
lake build
lake env lean --stdin <<'EOF'
import Connectivity
#print axioms MinusOne.Connectivity.generate_replay
#print axioms MinusOne.Connectivity.conjecture14
EOF
```

Both theorems depend solely on `[propext, Classical.choice, Quot.sound]`.

| Module | Role |
|---|---|
| [`lean/MinusOne.lean`](lean/MinusOne.lean) | `Table`, $`2 \times 2 \times 2`$ `Move`, `-1` lower bound `Safe`, `replay` / `Valid`, two-way margin conservation (`margins`) |
| [`lean/PrefixModel.lean`](lean/PrefixModel.lean) | `Nonnegative`, `SameMargins`, cumulative differences `cumulative`, table reconstruction `restore`, `InBox` |
| [`lean/MatrixRounding.lean`](lean/MatrixRounding.lean) | Constructive zero-line-sum floor/ceiling matrix rounding (`roundMatrix`) via fractional bipartite cycle cancellation |
| [`lean/TimeGrid.lean`](lean/TimeGrid.lean) | Common-denominator time grid and midpoint box inclusion (`TimeGrid.midpoint`) |
| [`lean/PrefixSafety.lean`](lean/PrefixSafety.lean) | Telescoping contiguous layer-interval bound `interval_safe`, yielding `restore_safe` and `restore_pairSafe` |
| [`lean/GridStates.lean`](lean/GridStates.lean) | Endpoint recovery (`grid_start`, `grid_finish`), boundary vanishing, and midpoint pairing (`grid_midpoint`) |
| [`lean/SignedCycles.lean`](lean/SignedCycles.lean) | Decomposition of zero-sum $`\{-1, 0, +1\}`$ difference matrices into sign-consistent simple alternating cycles |
| [`lean/Hexagon.lean`](lean/Hexagon.lean), [`lean/Cycle.lean`](lean/Cycle.lean) | Chord-order selection and recursive decomposition of simple alternating cycles of length $`2m`$ into $`2 \times 2 \times 2`$ moves |
| [`lean/BoundaryPath.lean`](lean/BoundaryPath.lean) | Certified single-boundary transition (`BoundaryPath.transition`) preserving midpoint rounding boxes |
| [`lean/Connectivity.lean`](lean/Connectivity.lean) | Full sweep across boundaries and time intervals (`generate`, `generate_replay`, `conjecture14`) |

### Reference Generator & Independent Checker

[`audit/`](audit/) provides dependency-free Python 3 tools to generate paths, verify saved certificates independently, and replay Lean's output:

```sh
cd audit
python3 -B check.py example.json example.moves.json
python3 -B exercise.py
python3 -B check_lean.py example.json   # replays Lean's Connectivity.generate through check.py
```

See [`audit/README.md`](audit/README.md) for certificate format and test coverage.

### Repository Structure

- [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex) — Compiled PDF paper, LaTeX manuscript, and BibTeX bibliography ([`paper/references.bib`](paper/references.bib))
- [`docs/proof.md`](docs/proof.md) — Self-contained mathematical proof (English & Japanese)
- [`docs/specification-audit.md`](docs/specification-audit.md) — Line-by-line specification audit against Yoshida–Barnhill Conjecture 14
- [`lean/`](lean/) — Lean 4.19.0 formal proof and executable path generator
- [`audit/`](audit/) — Python reference path generator, standalone certificate checker, Lean bridge, and $`5 \times 5 \times 5`$ benchmark
- [`notes/`](notes/) — Archive of intermediate mathematical notes (e.g., $`4 \times 4 \times 4`$ Markov-basis proof, special graph classes, derivation logs)

---

## 日本語

本リポジトリは、**三種類の二次周辺和が一致する任意サイズ $`I \times J \times K`$ の非負整数三元分割表の対が、途中の全セル値を $`-1`$ 以上に保ったまま $`2 \times 2 \times 2`$ 基本移動だけで結べること**の構成的証明と、**Lean 4** による完全な形式検証を収録しています。特にこの結果から、**Yoshida–Barnhill (2024; `arXiv:2205.07167`) の予想14（Conjecture 14）** が肯定的に解決されます。

### 主結果

構造的ゼロを課さない $`I \times J \times K`$ 三元分割表（$`I, J, K \in \mathbb{N}`$）の**三元交互作用なしモデル**において、ファイバーは三種類の二次周辺和

$$\sum_{i=1}^I X_{ijk}, \qquad \sum_{j=1}^J X_{ijk}, \qquad \sum_{k=1}^K X_{ijk}$$

によって定まります。**$`2 \times 2 \times 2`$ 基本移動**とは、各軸から相異なる2添字 $`i \neq i'`$, $`j \neq j'`$, $`k \neq k'`$ を選び、$`\{i, i'\} \times \{j, j'\} \times \{k, k'\}`$ の8セルに交互符号で $`\pm 1`$ を加減する操作です。途中表を非負に限ると、連結化に必要なマルコフ基底の次数は表サイズとともに際限なく増大します（De Loera & Onn 2006）。これに対し、途中表のセル値に $`-1`$ まで許す緩和を導入すると、任意サイズで基本移動のみによる連結性が成り立ちます：

> **定理1（一般の $`-1`$ 緩和連結性）.** 任意の自然数 $`I, J, K \in \mathbb{N}`$ と、三種類の二次周辺和がすべて等しい任意の非負整数表 $`X, Y \in \mathbb{Z}_{\ge 0}^{I \times J \times K}`$ に対し、すべての途中表 $`Z`$ の全セルを $`Z_{ijk} \ge -1`$ に保ちながら $`X`$ から $`Y`$ へ至る $`2 \times 2 \times 2`$ 基本移動の有限列が存在する。

> **系2（Yoshida–Barnhill 予想14の解決）.** $`I > 3, J > 3, K > 3`$ を満たす任意の三元分割表において、三元交互作用なしモデルの任意のファイバー $`\mathcal{F}_{A,b}`$ に属するすべての表は、セル値 $`X_{ijk} \ge -1`$ を許す緩和状態空間 $`\bar{\mathcal{F}}_{A,b} = \{u \in \mathbb{Z}^{IJK} : Au = b,\ u \ge -\mathbf{1}\}`$ 内で $`2 \times 2 \times 2`$ 基本移動により連結である。

**既知結果との関係と最適性：**
- $`-1`$ 緩和での基本移動連結性は、これまで $`2 \times J \times K`$（Bunea & Besag 2000; Yoshida & Barnhill 2024, Theorem 13）、$`3 \times 3 \times K`$（Lee 2018）、$`3 \times 4 \times K`$（Yoshida & Barnhill 2024, Proposition 11）で示されており、全軸4以上の一般ケースが予想14として未解決でした。
- 下限 $`-1`$ は $`2 \times 3 \times 3`$ の時点で既に**最適**です（非負のままでは基本移動が1手も打てず孤立する端点が存在します）。
- また、[`audit/example.json`](audit/example.json) の $`5 \times 5 \times 5`$ 例が示す通り、両端点から位置別移動量 $`1`$ 以内にある**単一の共通中継表 $`Z \ge -1`$ は一般には存在せず**、多段階の時刻分割が本質的に必要となります。

### 証明の骨子

完全な数学的証明は [`docs/proof.md`](docs/proof.md) にまとめています。マルコフ基底の列挙には依存せず、次の3段階で構成します：

1. **層の累積差のゼロ周辺和丸め：** 個々の層ではなく層の累積差 $`P_\ell = \sum_{k=1}^\ell (Y_k - X_k)`$（$`P_0 = P_K = 0`$）をとり、時刻 $`t \in [0, 1]`$ の $`t P_\ell`$ を行和・列和ゼロかつ誤差絶対値 $`1`$ 未満の整数行列 $`Q_\ell`$ に丸めます。$`Z_k = X_k + Q_k - Q_{k-1}`$ と復元すると、任意の連続層区間 $`[a, b]`$ の和で内部の丸め誤差が相殺し、非負の補間項と両端2つの誤差（各々絶対値 $`< 1`$）だけが残ります。したがって任意の連続層和は $`-2`$ より大きい整数すなわち $`-1`$ 以上となり、**単層 $`Z_k \ge -1`$ と隣接二層和 $`Z_k + Z_{k+1} \ge -1`$ が同時に保証されます**。
2. **有理閾値時刻の分割と中点での閉路遷移：** $`t P_\ell`$ の成分が整数を横切る有限個の有理時刻で $`[0, 1]`$ を分割すると、隣接分点の状態 $`Q^{(s)}, Q^{(s+1)}`$ は区間中点 $`t^*`$ で共通の丸め箱に入ります。内部境界を1つずつ、行和・列和ゼロの差を分解した有向単純交互閉路に沿って更新することで、各閉路の前後で常に $`t^*`$ の丸め条件が保たれます。
3. **隣接二層和を用いた長い閉路の安全な弦分割：** 二層 $`A, B \ge -1`$ が $`A + B \ge -1`$ を満たすとき、長さ6以上の単純交互閉路に弦 $`e`$ を引いて2つの短い閉路に分割します。弦において $`A_e + B_e \ge -1`$ から $`\max(A_e, B_e) \ge 0`$ が成り立つため、$`0`$ 以上の側から $`1`$ を引く短い閉路を先に実行すれば、一手ごとの $`2 \times 2 \times 2`$ 基本移動すべてで下限 $`-1`$ が保たれます。

### Lean 4 による形式検証

[`lean/`](lean/) に **Lean 4.19.0**（標準ライブラリ `Std` のみ使用）による完全な形式化を収録しています。`sorry` や独自公理は一切含まず、主定理 [`MinusOne.Connectivity.generate_replay`](lean/Connectivity.lean#L112-L114) と予想14の系 [`MinusOne.Connectivity.conjecture14`](lean/Connectivity.lean#L116-L118) の依存公理は `[propext, Classical.choice, Quot.sound]` のみです。原論文の定義との一対一照合は [`docs/specification-audit.md`](docs/specification-audit.md) を参照してください。

```sh
cd lean
lake build
lake env lean --stdin <<'EOF'
import Connectivity
#print axioms MinusOne.Connectivity.generate_replay
#print axioms MinusOne.Connectivity.conjecture14
EOF
```

### 経路生成器と独立検査器

[`audit/`](audit/) には Python 3 標準ライブラリのみで動作する経路生成器、独立した証明書検査器 `check.py`、および Lean が生成した移動列を `check.py` で再生する `check_lean.py` があります（詳細は [`audit/README.md`](audit/README.md)）：

```sh
cd audit
python3 -B check.py example.json example.moves.json
python3 -B exercise.py
python3 -B check_lean.py example.json
```

### ディレクトリ構成

- [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex) — コンパイル済み論文 PDF・LaTeX 原稿・BibTeX 書誌ファイル（[`paper/references.bib`](paper/references.bib)）
- [`docs/proof.md`](docs/proof.md) — 構成的証明の全文と最適性・限界の解説（日英併記）
- [`docs/specification-audit.md`](docs/specification-audit.md) — Yoshida–Barnhill 予想14と Lean 仕様定義の項目別照合記録（日英併記）
- [`lean/`](lean/) — Lean 4.19.0 による形式証明および実行可能な経路生成器
- [`audit/`](audit/) — Python 参照実装、独立証明書検査器、Lean 再生ブリッジ、$`5 \times 5 \times 5`$ 例題
- [`notes/`](notes/) — 導出過程の研究ノートアーカイブ（$`4 \times 4 \times 4`$ の基底15型による別証明、各種グラフクラス、形式化ログ等）

---

## References / 参考文献

1. **Ruriko Yoshida and David Barnhill (2024).** *Connecting Tables by Allowing Negative Cell Counts.* Journal of Statistical Theory and Practice, **18**(3), Article 28. DOI: [`10.1007/s42519-024-00381-8`](https://doi.org/10.1007/s42519-024-00381-8) · Preprint: [`arXiv:2205.07167`](https://arxiv.org/abs/2205.07167).
   - Formulates **Conjecture 14** ($`I, J, K > 3`$ under the no-three-way interaction model with $`X_{ijk} \ge -1`$) and establishes the $`2 \times J \times K`$ (Theorem 13) and $`3 \times 4 \times K`$ (Proposition 11) cases. / 予想14の出典（および $`2 \times J \times K`$・$`3 \times 4 \times K`$ の証明）。
2. **Félix Almendra-Hernández, Jesús A. De Loera, and Sonja Petrović (2024).** *Markov Bases: A 25 Year Update.* Journal of the American Statistical Association, **119**(546), 1667–1682. DOI: [`10.1080/01621459.2024.2310181`](https://doi.org/10.1080/01621459.2024.2310181).
   - Comprehensive survey (§4) of Markov bases, degree obstructions, and state-space relaxations allowing negative cell counts. / マルコフ基底の複雑性と負値緩和サンプリングに関する総説（§4）。
3. **Persi Diaconis and Bernd Sturmfels (1998).** *Algebraic Algorithms for Sampling from Conditional Distributions.* The Annals of Statistics, **26**(1), 363–397. DOI: [`10.1214/aos/1030563990`](https://doi.org/10.1214/aos/1030563990).
   - Introduces Markov bases and fiber graphs $`\mathcal{G}(\mathcal{F}_{A,b}, \mathcal{M})`$ for log-linear contingency table models. / マルコフ基底とファイバーグラフの原典。
4. **Jesús A. De Loera and Shmuel Onn (2006).** *Markov bases of three-way tables are arbitrarily complicated.* Journal of Symbolic Computation, **41**(2), 173–181. DOI: [`10.1016/j.jsc.2005.04.010`](https://doi.org/10.1016/j.jsc.2005.04.010).
   - Proves that nonnegative Markov bases for three-way tables with fixed two-way margins require moves of arbitrarily large degree, motivating $`-1`$ relaxation with $`2 \times 2 \times 2`$ moves. / 非負途中表のみでは三元表のマルコフ基底が任意に複雑化することの証明。
5. **Florentina Bunea and Julian Besag (2000).** *MCMC in $`I \times J \times K`$ contingency tables.* In *Monte Carlo Methods* (N. Madras, ed.), Fields Institute Communications, Vol. **26**, pp. 25–36, American Mathematical Society.
   - Early investigation of MCMC with basic $`2 \times 2 \times 2`$ moves allowing $`-1`$ entries and connectivity for $`2 \times J \times K`$ tables. / 基本移動に $`-1`$ セルを許す MCMC と二層表の連結性の先駆的研究。
6. **Yuguo Chen, Ian H. Dinwoodie, Adrian Dobra, and Mark Huber (2005).** *Lattice points, contingency tables, and sampling.* In *Integer Points in Polyhedra — Geometry, Number Theory, Algebra, Optimization*, Contemporary Mathematics, Vol. **374**, pp. 65–78, American Mathematical Society.
   - Studies lattice-basis moves and state-space relaxation allowing cell counts down to $`-1`$. / 格子基底と $`-1`$ 緩和によるファイバー探索の研究。
7. **Yuguo Chen, Ian H. Dinwoodie, and Ruriko Yoshida (2009).** *Markov Chains, Quotient Ideals, and Connectivity with Positive Margins.* In *Algebraic and Geometric Methods in Statistics* (P. Gibilisco et al., eds.), pp. 101–112, Cambridge University Press.
   - Algebraic criteria relating strict positivity of margins ($`u \ge \mathbf{1}`$) to connectivity under $`-1`$ relaxation ($`u \ge -\mathbf{1}`$). / 正値周辺和ファイバーと $`-1`$ 緩和連結性のイデアル論的特徴付け。
8. **Fabio Rapallo and Ruriko Yoshida (2010).** *Markov bases and subbases for bounded contingency tables.* Annals of the Institute of Statistical Mathematics, **62**, 785–805. DOI: [`10.1007/s10463-008-0179-2`](https://doi.org/10.1007/s10463-008-0179-2).
   - Establishes connectivity for bounded two-way tables with positive margins, equivalent to $`2 \times J \times K`$ tables under $`-1`$ relaxation. / 上限付き二元表の連結性（$`2 \times J \times K`$ の $`-1`$ 緩和連結性に対応）。
9. **Satoshi Aoki and Akimichi Takemura (2003a).** *Minimal basis for a connected Markov chain over $`3 \times 3 \times K`$ contingency tables with fixed two-dimensional marginals.* Australian & New Zealand Journal of Statistics, **45**(2), 229–249. DOI: [`10.1111/1467-842X.00279`](https://doi.org/10.1111/1467-842X.00279).
   - Characterizes the minimal Markov basis for $`3 \times 3 \times K`$ tables. / $`3 \times 3 \times K`$ 分割表の最小マルコフ基底の決定。
10. **Satoshi Aoki and Akimichi Takemura (2003b).** *The list of indispensable moves of the unique minimal Markov basis for $`3 \times 4 \times K`$ and $`4 \times 4 \times 4`$ contingency tables with fixed two-dimensional marginals.* Technical Report METR 2003-38, University of Tokyo.
    - Enumerates the indispensable moves used in Yoshida–Barnhill's proof for $`3 \times 4 \times K`$. / $`3 \times 4 \times K`$ および $`4 \times 4 \times 4`$ の不可欠移動の分類。
11. **Raymond Hemmecke and Peter N. Malkin (2009).** *Computing generating sets of lattice ideals and Markov bases of lattice polymers.* Journal of Symbolic Computation, **44**(10), 1463–1476. DOI: [`10.1016/j.jsc.2009.04.006`](https://doi.org/10.1016/j.jsc.2009.04.006) · Preprint: [`arXiv:math/0508359`](https://arxiv.org/abs/math/0508359).
    - Lists the $`15`$ symmetry classes of the complete Markov basis for $`4 \times 4 \times 4`$ tables (used in the independent $`4 \times 4 \times 4`$ verification in [`notes/2026-12-09-four-cube.md`](notes/2026-12-09-four-cube.md)). / $`4 \times 4 \times 4`$ マルコフ基底の15対称型の決定。
12. **Seungchan Lee (2018).** *Markov Chain Monte Carlo and Exact Conditional Tests with Three-Way Contingency Tables.* Master's Thesis, Naval Postgraduate School. URI: [`http://hdl.handle.net/10945/59705`](http://hdl.handle.net/10945/59705).
    - Proves $`-1`$ relaxation connectivity via $`2 \times 2 \times 2`$ basic moves for $`3 \times 3 \times K`$ tables ($`K \ge 3`$). / $`3 \times 3 \times K`$ 表における基本移動の $`-1`$ 緩和連結性の証明。
