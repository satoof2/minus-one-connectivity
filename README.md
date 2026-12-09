# Connecting Three-Way Contingency Tables with −1 Relaxation<br>三元分割表の −1 緩和連結性

[English](#english) | [日本語](#日本語) | [References / 参考文献](#references--参考文献)

---

## English

This repository provides a top-down constructive proof and a complete **Lean 4** formalization showing that **any two nonnegative integer three-way tables of arbitrary size $`I \times J \times K`$ with identical two-way sums can be connected by $`2 \times 2 \times 2`$ basic moves while keeping every intermediate cell count at least $`-1`$**. In particular, this settles **Conjecture 14 of Yoshida and Barnhill (2024; `arXiv:2205.07167`)** in the affirmative.

### Manuscripts in `paper/`

- **[`paper/main.pdf`](paper/main.pdf)** ([`paper/main.tex`](paper/main.tex)) — Top-down English paper with 13 diagrams, worked examples, two self-contained 2D grid modules (Sections 4 and 5, readable independently), a $`5 \times 5 \times 5`$ parity obstruction, and Lean 4 formalization details.
- **[`paper/elementary-draft.pdf`](paper/elementary-draft.pdf)** ([`paper/elementary-draft.tex`](paper/elementary-draft.tex)) — Self-contained Japanese exposition written at a middle- and high-school mathematics level, defining every term and symbol from scratch with explicit cell indices and step-by-step illustrations.

### Problem Setup and Main Result

Let $`I, J, K \ge 1`$ be positive integers. A **three-way table** $`X`$ of size $`I \times J \times K`$ stores an integer $`X(i, j, k)`$ in each cell $`(i, j, k)`$ with row index $`i \in \{1, \dots, I\}`$, column index $`j \in \{1, \dots, J\}`$, and layer (sheet) index $`k \in \{1, \dots, K\}`$ (with no structural zeros imposed). Two tables $`X`$ and $`Y`$ have **identical two-way sums** (the *no-three-way interaction model*) if their row sums, column sums, and vertical (tube) sums agree everywhere:

$$\sum_{j=1}^{J} X(i, j, k) = \sum_{j=1}^{J} Y(i, j, k), \qquad \sum_{i=1}^{I} X(i, j, k) = \sum_{i=1}^{I} Y(i, j, k), \qquad \sum_{k=1}^{K} X(i, j, k) = \sum_{k=1}^{K} Y(i, j, k)$$

for all $`i \in \{1, \dots, I\}`$, $`j \in \{1, \dots, J\}`$, and $`k \in \{1, \dots, K\}`$.

A **$`2 \times 2 \times 2`$ basic move** picks two distinct rows $`i_1 \neq i_2`$, two distinct columns $`j_1 \neq j_2`$, and two distinct layers $`k_1 \neq k_2`$:
- on layer $`k_1`$, it adds $`+1`$ to $`(i_1, j_1, k_1)`$, $`(i_2, j_2, k_1)`$ and $`-1`$ to $`(i_1, j_2, k_1)`$, $`(i_2, j_1, k_1)`$;
- on layer $`k_2`$, it reverses signs, adding $`-1`$ to $`(i_1, j_1, k_2)`$, $`(i_2, j_2, k_2)`$ and $`+1`$ to $`(i_1, j_2, k_2)`$, $`(i_2, j_1, k_2)`$.

Every basic move leaves all three families of two-way sums unchanged. If every intermediate table is required to stay nonnegative ($`\ge 0`$), basic moves can get completely stuck even on $`3 \times 3 \times 2`$ tables, and connecting all tables requires move sets (*Markov bases*) of arbitrarily large size and degree as $`I, J, K`$ grow (De Loera & Onn 2006). Allowing intermediate cells to drop to $`-1`$ (never $`-2`$ or below) is the smallest possible integer relaxation—and suffices universally:

> **Theorem 1 (General $`-1`$ Relaxation Connectivity).** For any positive integers $`I, J, K`$ and any two tables $`X, Y`$ of nonnegative integers ($`X(i, j, k) \ge 0`$, $`Y(i, j, k) \ge 0`$) with identical two-way sums, there exists a finite sequence of $`2 \times 2 \times 2`$ basic moves transforming $`X`$ into $`Y`$ such that every table $`Z`$ visited along the sequence satisfies $`Z(i, j, k) \ge -1`$ for all $`(i, j, k)`$.

> **Corollary 2 (Resolution of Yoshida–Barnhill Conjecture 14).** For all integers $`I > 3, J > 3, K > 3`$, $`2 \times 2 \times 2`$ basic moves connect all nonnegative tables in every fiber of the no-three-way interaction model within the $`-1`$-relaxed fiber $`\{Z \in \mathbb{Z}^{I \times J \times K} : Z \text{ has the prescribed two-way sums and } Z(i, j, k) \ge -1\}`$.

**Prior cases and structural sharpness:**
- Connectivity under $`-1`$ relaxation was previously proved for $`2 \times J \times K`$ (Bunea & Besag 2000; Rapallo & Yoshida 2010; Yoshida & Barnhill 2024, Theorem 13), $`3 \times 3 \times K`$ (Lee 2018), and $`3 \times 4 \times K`$ (Yoshida & Barnhill 2024, Proposition 11), leaving $`I, J, K > 3`$ open as Conjecture 14.
- **Sharpness of $`-1`$:** Already for $`3 \times 3 \times 2`$ (equivalently $`2 \times 3 \times 3`$), there exist distinct nonnegative tables with identical two-way sums from which *every* basic move creates a $`-1`$ cell (see Section 1.3 and Section 6.1 of [`paper/main.pdf`](paper/main.pdf)).
- **Necessity of multi-step waypoints:** There exist $`5 \times 5 \times 5`$ tables ([`audit/example.json`](audit/example.json), Proposition 6.4 of [`paper/main.pdf`](paper/main.pdf)) admitting **no single common integer intermediate table** $`Z`$ (even allowing arbitrarily negative entries) within vertical transfer distance $`1`$ of both endpoints.

### Top-Down Proof Blueprint (3 Core Ideas + 2 Standalone 2D Theorems)

For $`0 \le t \le 1`$, the straight-line fractional mixture $`W_t(i, j, k) = (1 - t) X(i, j, k) + t Y(i, j, k)`$ satisfies $`W_t(i, j, k) \ge 0`$ everywhere and shares all two-way sums of $`X`$, but has fractional entries. Rounding each cell $`W_t(i, j, k)`$ independently fails for two reasons: it breaks the two-way sums, and rounding errors on adjacent layers $`k`$ and $`k + 1`$ can add up (e.g. $`-0.9 + (-0.9) = -1.8`$) and drop $`Z(i, j, k) + Z(i, j, k + 1)`$ to $`-2`$. Our construction overcomes this in three steps:

1. **Idea 1 — Zero-line-sum rounding of cumulative layer differences:**
   Place horizontal cuts $`\ell = 0, 1, \dots, K`$ between layers and form the cumulative layer difference at each position $`(i, j)`$:
   $$P_\ell(i, j) = \sum_{k=1}^{\ell} \bigl(Y(i, j, k) - X(i, j, k)\bigr) \qquad \bigl(P_0(i, j) = P_K(i, j) = 0\bigr).$$
   For every cut $`\ell`$, all row sums and column sums of $`P_\ell`$ are $`0`$. By **Planar Grid Theorem I** (Section 4 of [`paper/main.pdf`](paper/main.pdf)), we can round $`t P_\ell(i, j)`$ to an integer grid $`Q_\ell(i, j)`$ satisfying $`\lfloor t P_\ell(i, j) \rfloor \le Q_\ell(i, j) \le \lceil t P_\ell(i, j) \rceil`$ (where $`\lfloor x \rfloor`$ and $`\lceil x \rceil`$ denote floor and ceiling, so $`|Q_\ell(i, j) - t P_\ell(i, j)| < 1`$) while keeping $`\sum_{j=1}^{J} Q_\ell(i, j) = 0`$ and $`\sum_{i=1}^{I} Q_\ell(i, j) = 0`$. Reconstructing
   $$Z_Q(i, j, k) = X(i, j, k) + Q_k(i, j) - Q_{k-1}(i, j)$$
   preserves all three two-way sums and causes interior cuts to cancel over any contiguous layer block $`1 \le a \le b \le K`$:
   $$\sum_{k=a}^{b} Z_Q(i, j, k) = \underbrace{\sum_{k=a}^{b} W_t(i, j, k)}_{\ge\, 0} + \underbrace{\bigl(Q_b(i, j) - t P_b(i, j)\bigr)}_{>\, -1} - \underbrace{\bigl(Q_{a-1}(i, j) - t P_{a-1}(i, j)\bigr)}_{<\, 1} > -2.$$
   Since the left-hand side is an integer strictly greater than $`-2`$, it is at least $`-1`$. Setting $`b = a`$ and $`b = a + 1`$ guarantees **both $`Z_Q(i, j, k) \ge -1`$ and $`Z_Q(i, j, k) + Z_Q(i, j, k + 1) \ge -1`$ simultaneously**.

2. **Idea 2 — Rational threshold times and one-cut-at-a-time midpoint updates:**
   Sort all rational times $`t \in [0, 1]`$ where some $`t P_\ell(i, j)`$ hits an integer into $`0 = t_0 < t_1 < \dots < t_M = 1`$. Because no integer is crossed on the open interval $`(t_s, t_{s+1})`$, the waypoint roundings $`Q^{(s)}`$ at $`t_s`$ and $`Q^{(s+1)}`$ at $`t_{s+1}`$ are **both** valid unit-roundings at the common midpoint $`t^* = \frac{1}{2}(t_s + t_{s+1})`$. Replacing $`Q^{(s)}_\ell`$ by $`Q^{(s+1)}_\ell`$ one internal cut $`\ell = 1, \dots, K - 1`$ at a time keeps every hybrid state valid at $`t^*`$, restricts the change to just the two adjacent layers $`\ell`$ and $`\ell + 1`$, and ensures $`\Delta(i, j) = Q^{(s+1)}_\ell(i, j) - Q^{(s)}_\ell(i, j) \in \{-1, 0, +1\}`$.

3. **Idea 3 — Cell-disjoint alternating cycles and detour splitting via $`A(i_*, j_*) + B(i_*, j_*) \ge -1`$:**
   Between adjacent layers $`A(i, j)`$ and $`B(i, j)`$, **Planar Grid Theorem II** (Section 5 of [`paper/main.pdf`](paper/main.pdf)) decomposes $`\Delta(i, j) \in \{-1, 0, +1\}`$ into cell-disjoint alternating cycles. A $`4`$-cell cycle is a single $`2 \times 2 \times 2`$ basic move. A cycle of $`2m \ge 6`$ cells is split across an off-cycle detour position $`(i_*, j_*)`$ into two shorter cycles $`C_1, C_2`$ that temporarily decrement either $`A(i_*, j_*)`$ or $`B(i_*, j_*)`$ by $`1`$. Because $`A(i_*, j_*) + B(i_*, j_*) \ge -1`$, at least one of $`A(i_*, j_*) \ge 0`$ or $`B(i_*, j_*) \ge 0`$ holds; running first whichever sub-cycle decrements a $`\ge 0`$ entry keeps every intermediate cell $`\ge -1`$ after every single basic move, yielding a path of length $`O(I^2 J^2 K^3 \|Y - X\|_\infty)`$.

### Lean 4 Formal Verification

The entire constructive proof and executable path generator are formalized in **Lean 4.19.0** ([`lean/`](lean/)) using only Lean's standard library (`Std`), with zero `sorry`s and no custom axioms. See [`docs/specification-audit.md`](docs/specification-audit.md) for a line-by-line audit of the ~40-line specification against Yoshida–Barnhill (2024).

Main theorems in [`lean/Connectivity.lean`](lean/Connectivity.lean):

```lean
theorem generate_replay {x y : Table I J K} (hx : Nonnegative x) (hy : Nonnegative y)
    (hm : SameMargins x y) : replay x (generate hx hy hm).val = some y

theorem conjecture14 (_hi : 3 < I) (_hj : 3 < J) (_hk : 3 < K)
    {x y : Table I J K} (hx : Nonnegative x) (hy : Nonnegative y) (hm : SameMargins x y) :
    ∃ ms, replay x ms = some y
```

To build and audit the axiom footprint from scratch:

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
| [`lean/MinusOne.lean`](lean/MinusOne.lean) | `Table`, $`2 \times 2 \times 2`$ `Move`, `-1` lower bound `Safe`, `replay` / `Valid`, two-way sum conservation (`margins`) |
| [`lean/PrefixModel.lean`](lean/PrefixModel.lean) | `Nonnegative`, `SameMargins`, cumulative differences `cumulative`, table reconstruction `restore`, `InBox` |
| [`lean/MatrixRounding.lean`](lean/MatrixRounding.lean) | Constructive zero-line-sum matrix rounding (`roundMatrix`, Planar Grid Theorem I) |
| [`lean/TimeGrid.lean`](lean/TimeGrid.lean) | Common-denominator integer time grid and midpoint inclusion (`TimeGrid.midpoint`) |
| [`lean/PrefixSafety.lean`](lean/PrefixSafety.lean) | Telescoping contiguous-layer bound `interval_safe`, yielding `restore_safe` and `restore_pairSafe` |
| [`lean/GridStates.lean`](lean/GridStates.lean) | Endpoint recovery (`grid_start`, `grid_finish`), boundary vanishing, and midpoint pairing (`grid_midpoint`) |
| [`lean/SignedCycles.lean`](lean/SignedCycles.lean) | Extraction of simple alternating cycles from zero-line-sum difference grids |
| [`lean/Hexagon.lean`](lean/Hexagon.lean), [`lean/Cycle.lean`](lean/Cycle.lean) | Detour-order selection and recursive splitting of length-$`2m`$ cycles into $`2 \times 2 \times 2`$ moves (Planar Grid Theorem II) |
| [`lean/BoundaryPath.lean`](lean/BoundaryPath.lean) | Certified single-cut transition (`BoundaryPath.transition`) preserving midpoint rounding boxes |
| [`lean/Connectivity.lean`](lean/Connectivity.lean) | Full sweep across cuts and time intervals (`generate`, `generate_replay`, `conjecture14`) |

### Reference Generator & Independent Checker

[`audit/`](audit/) provides dependency-free Python 3 scripts to generate paths, verify saved certificates independently, and replay Lean's output:

```sh
cd audit
python3 -B check.py example.json example.moves.json
python3 -B exercise.py
python3 -B check_lean.py example.json   # replays Lean's Connectivity.generate through check.py
```

See [`audit/README.md`](audit/README.md) for certificate format and test coverage.

### Repository Structure

- [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex) · [`paper/references.bib`](paper/references.bib) — English paper (top-down exposition with diagrams and standalone 2D modules)
- [`paper/elementary-draft.pdf`](paper/elementary-draft.pdf) · [`paper/elementary-draft.tex`](paper/elementary-draft.tex) — Japanese elementary exposition (middle/high-school level, zero undefined terms, standalone 2D modules)
- [`docs/proof.md`](docs/proof.md) — Concise mathematical proof summary (English & Japanese)
- [`docs/specification-audit.md`](docs/specification-audit.md) — Line-by-line specification audit against Yoshida–Barnhill Conjecture 14
- [`lean/`](lean/) — Lean 4.19.0 formal proof and executable path generator
- [`audit/`](audit/) — Python reference path generator, standalone certificate checker, Lean bridge, and $`5 \times 5 \times 5`$ benchmark
- [`notes/`](notes/) — Archive of intermediate research notes (e.g., $`4 \times 4 \times 4`$ Markov-basis check, special graph classes, derivation logs)

---

## 日本語

本リポジトリは、**3方向の合計（行の合計・列の合計・縦方向の串刺しの合計）がすべて等しい任意の大きさ $`I \times J \times K`$ の非負整数3次元数表（三元分割表）の対が、途中のすべてのマスの値を $`-1`$ 以上に保ったまま $`2 \times 2 \times 2`$ 基本移動だけで必ず移し替えられること**の構成的証明と、**Lean 4** による完全な形式検証を収録しています。特にこの結果から、**Yoshida–Barnhill (2024; `arXiv:2205.07167`) の予想14（Conjecture 14）** が肯定的に解決されます。

### 論文・解説草稿（`paper/`）

どちらも**トップダウン（全体像とアイディア $\to$ 全体の組み立て証明 $\to$ 独立して読める2つの平面パズル）**の構成で書かれており、未定義の用語や添え字の省略を排して図と具体例で追えるようにしています：
- **[`paper/elementary-draft.pdf`](paper/elementary-draft.pdf)**（[`paper/elementary-draft.tex`](paper/elementary-draft.tex)）— **中学・高校生向け日本語解説草稿（全32ページ・図13点）**。予備知識を整数・分数・文字式・不等式のみとし、直感的説明の節も含めて登場するすべての言葉・記号をその場で定義し、難しい2つの平面定理（第4節・第5節）はそれぞれ単独で開いても読める構成にした完全証明です。
- **[`paper/main.pdf`](paper/main.pdf)**（[`paper/main.tex`](paper/main.tex)）— **英語論文版**。上記と同じトップダウン構成・明示的な添え字・図解・独立した2つの平面定理モジュール（Sections 4–5）に加え、多段階中継点の必要性を示す $`5 \times 5 \times 5`$ の奇閉路障害定理や多項式手数評価、Lean 4 形式検証の詳細を収録しています。

### 問題のルールと主結果

$`I, J, K \ge 1`$ を正の整数とします。縦 $`I`$ 行・横 $`J`$ 列のマス目（**シート**／層）を上から下へ $`K`$ 枚重ねた **3次元数表（三元分割表）** $`X`$ において、上から $`k`$ 枚目（$`1 \le k \le K`$）のシートの $`i`$ 行目（$`1 \le i \le I`$）・$`j`$ 列目（$`1 \le j \le J`$）のマスの整数を $`X(i, j, k)`$ と書きます（特定のマスを途中も $`0`$ に固定する「構造的ゼロ」はないものとします）。2つの数表 $`X`$ と $`Y`$ の**3種類の合計（二次周辺和）がすべて等しい**とは、すべての $`i, j, k`$ について

$$\sum_{j=1}^{J} X(i, j, k) = \sum_{j=1}^{J} Y(i, j, k) \text{（行の合計）}, \quad \sum_{i=1}^{I} X(i, j, k) = \sum_{i=1}^{I} Y(i, j, k) \text{（列の合計）}, \quad \sum_{k=1}^{K} X(i, j, k) = \sum_{k=1}^{K} Y(i, j, k) \text{（串刺しの合計）}$$

が成り立つことをいいます。

**$`2 \times 2 \times 2`$ 基本移動**とは、異なる2つの行 $`i_1 \neq i_2`$、異なる2つの列 $`j_1 \neq j_2`$、異なる2枚のシート $`k_1 \neq k_2`$ を選び、次の8マスだけを $`\pm 1`$ 動かす最小の合計保存操作です：
- シート $`k_1`$ の $`(i_1, j_1, k_1)`$, $`(i_2, j_2, k_1)`$ に $`+1`$ を加え、$`(i_1, j_2, k_1)`$, $`(i_2, j_1, k_1)`$ に $`-1`$ を加える。
- シート $`k_2`$ の $`(i_1, j_1, k_2)`$, $`(i_2, j_2, k_2)`$ に $`-1`$ を加え、$`(i_1, j_2, k_2)`$, $`(i_2, j_1, k_2)`$ に $`+1`$ を加える。

もし「途中の表でもすべてのマスを $`0`$ 以上に保つ」というルールにすると、$`3 \times 3 \times 2`$ の小さな表ですら基本移動を1回も行えずに詰む対が存在し、一般の表を結ぶのに必要な移動パターン（マルコフ基底）は表が大きくなるにつれて際限なく複雑になります（De Loera & Onn 2006）。ところが、**途中の表でマスの値が $`-1`$ になることまで許す**（$`-2`$ 以下は一切許さない）という最小限の緩和を行うだけで、どんな大きさの表でも基本移動だけで必ず行き来できるようになります：

> **定理1（一般の $`-1`$ 緩和連結性）.** 任意の正の整数 $`I, J, K`$ と、すべてのマスが $`0`$ 以上の整数（$`X(i, j, k) \ge 0`$, $`Y(i, j, k) \ge 0`$）であって3種類の合計がすべて等しい任意の2つの表 $`X, Y`$ に対し、$`X`$ から $`Y`$ へ移る有限個の $`2 \times 2 \times 2`$ 基本移動の列であって、途中に現れるすべての表 $`Z`$ のすべてのマス $`(i, j, k)`$ で $`Z(i, j, k) \ge -1`$ を満たすものが存在する。

> **系2（Yoshida–Barnhill 予想14の解決）.** $`I > 3, J > 3, K > 3`$ を満たす任意の三元分割表において、三元交互作用なしモデルの同じ二次周辺和を持つすべての非負整数表は、全セル $`Z(i, j, k) \ge -1`$ の緩和状態空間内で $`2 \times 2 \times 2`$ 基本移動により連結である。

**背景と最適性：**
- $`-1`$ 緩和での基本移動連結性は、これまで $`2 \times J \times K`$（Bunea & Besag 2000; Rapallo & Yoshida 2010; Yoshida & Barnhill 2024, Theorem 13）、$`3 \times 3 \times K`$（Lee 2018）、$`3 \times 4 \times K`$（Yoshida & Barnhill 2024, Proposition 11）で証明されており、全軸4以上の一般ケースが予想14として未解決でした。
- **下限 $`-1`$ の最適性：** $`3 \times 3 \times 2`$（軸を入れかえれば $`2 \times 3 \times 3`$）の時点で、どの基本移動を1回行っても必ず $`-1`$ が生じる非負表の対が存在します（[`paper/elementary-draft.pdf`](paper/elementary-draft.pdf) 例1.3・第6.1節）。
- **多段階中継点の必要性：** [`audit/example.json`](audit/example.json)（[`paper/main.pdf`](paper/main.pdf) Proposition 6.4）の $`5 \times 5 \times 5`$ 例では、両端からの位置ごとの移動距離を $`1`$ 以下に抑える**単一の共通中継表 $`Z`$ は（たとえどんな負の整数を許しても）存在せず**、時刻を複数に区切って中継点を並べる仕組みが本質的に必要です。

### トップダウンで見る証明の3つのアイディア

$`0 \le t \le 1`$ に対し、$`X`$ と $`Y`$ を $`(1-t):t`$ で混ぜた分数の表 $`W_t(i, j, k) = (1 - t) X(i, j, k) + t Y(i, j, k)`$ は、つねに全マス $`0`$ 以上で3種類の合計も $`X`$ と一致します。この分数の道をガイドラインにして近くに整数の表（中継点）を並べてつなぎたいのですが、$`W_t(i, j, k)`$ を1マスずつ別々に整数へ丸めると、(1) 3種類の合計が崩れ、(2) 隣り合うシート $`k`$ と $`k+1`$ を足したときに丸め誤差が積み重なって（例：$`-0.9 + (-0.9) = -1.8`$）2枚の和が $`-2`$ に落ちてしまいます。証明は次の3つのアイディアでこの壁を突破します：

1. **アイディア1 — 各マスではなく「上からの累積の増減」を合計 $`0`$ のまま丸める：**
   重ねたシートの間の各切れ目 $`\ell \in \{0, 1, \dots, K\}`$ と各平面位置 $`(i, j)`$ ごとに、シート $`1`$ からシート $`\ell`$ までの累積の増減
   $$P_\ell(i, j) = \sum_{k=1}^{\ell} \bigl(Y(i, j, k) - X(i, j, k)\bigr) \qquad \bigl(P_0(i, j) = P_K(i, j) = 0\bigr)$$
   を作ります。どの切れ目 $`\ell`$ でも $`P_\ell`$ の各行の和・各列の和は $`0`$ です。そこで**平面マス目の定理I**（[`paper/elementary-draft.pdf`](paper/elementary-draft.pdf) 第4節で独立に証明）を使い、$`t P_\ell(i, j)`$ を切り捨て $`\lfloor t P_\ell(i, j) \rfloor`$ 以上・切り上げ $`\lceil t P_\ell(i, j) \rceil`$ 以下（誤差の絶対値 $`1`$ 未満）に収めつつ、行の和も列の和も $`0`$ のままにした整数マス目 $`Q_\ell(i, j)`$ を選び、隣どうしの切れ目の引き算
   $$Z_Q(i, j, k) = X(i, j, k) + Q_k(i, j) - Q_{k-1}(i, j)$$
   で整数の表 $`Z_Q`$ を作ります。すると3種類の合計がすべて $`X`$ と一致するだけでなく、任意の連続するシート $`a \le k \le b`$ を足したときに途中の切れ目がすべて打ち消し合い、
   $$\sum_{k=a}^{b} Z_Q(i, j, k) = \underbrace{\sum_{k=a}^{b} W_t(i, j, k)}_{0\text{ 以上}} + \underbrace{\bigl(Q_b(i, j) - t P_b(i, j)\bigr)}_{-1\text{ より大}} - \underbrace{\bigl(Q_{a-1}(i, j) - t P_{a-1}(i, j)\bigr)}_{1\text{ より小}} > -2$$
   となります。左辺は整数なので必ず $`-1`$ 以上となり、**1枚ずつの $`Z_Q(i, j, k) \ge -1`$（$`b = a`$）と、隣り合う2枚の和 $`Z_Q(i, j, k) + Z_Q(i, j, k + 1) \ge -1`$（$`b = a + 1`$）が同時に手に入ります**。

2. **アイディア2 — $`t P_\ell(i, j)`$ が整数を横切る時刻で区切り、中点 $`t^*`$ で1切れ目ずつ取りかえる：**
   どこかの $`t P_\ell(i, j)`$ が整数になる有理数の時刻をすべて集めて $`0 = t_0 < t_1 < \dots < t_M = 1`$ と並べます。隣り合う区切りの開区間 $`(t_s, t_{s+1})`$ ではどの値も整数を横切らないため、左端 $`t_s`$ の丸め $`Q^{(s)}`$ も右端 $`t_{s+1}`$ の丸め $`Q^{(s+1)}`$ も、真ん中の時刻 $`t^* = \frac{1}{2}(t_s + t_{s+1})`$ の切り捨て・切り上げ区間（幅 $`1`$ 以下）に共通して収まります。これにより、内部の切れ目 $`\ell = 1, \dots, K - 1`$ を1つずつ順番に $`Q^{(s)}_\ell`$ から $`Q^{(s+1)}_\ell`$ へ取りかえても途中の中継点はすべて時刻 $`t^*`$ の性質（全マス $`\ge -1`$ かつ隣接2枚の和も $`\ge -1`$）を保ち、しかも1回の取りかえで変化するのはシート $`\ell`$ とシート $`\ell + 1`$ の2枚だけ・差 $`\Delta(i, j) = Q^{(s+1)}_\ell(i, j) - Q^{(s)}_\ell(i, j)`$ も $`\{-1, 0, +1\}`$ だけになります。

3. **アイディア3 — 2枚の差を重ならない「交互の輪」に分け、$`A(i_*, j_*) + B(i_*, j_*) \ge -1`$ を使って寄り道マスで切る：**
   隣り合う2枚のシート $`A(i, j), B(i, j)`$ の間で $`\Delta(i, j) \in \{-1, 0, +1\}`$ を移す問題は、**平面マス目の定理II**（[`paper/elementary-draft.pdf`](paper/elementary-draft.pdf) 第5節で独立に証明）で解きます。まず行・列の和が $`0`$ であることから $`\Delta`$ を互いに重ならない「$`+1, -1`$ が縦横交互に並ぶ輪」に分解します。4マスの輪はそのまま基本移動1回です。6マス以上の長い輪は、輪に含まれない1つの**寄り道マス** $`(i_*, j_*)`$ を借りて2つの短い輪 $`C_1, C_2`$ に切り分けます。片方だけを実行した直後、寄り道マスでは $`A(i_*, j_*)`$ か $`B(i_*, j_*)`$ の一方が一時的に $`1`$ 減りますが、アイディア1で用意した $`A(i_*, j_*) + B(i_*, j_*) \ge -1`$ により、2つの整数 $`A(i_*, j_*), B(i_*, j_*)`$ が両方同時に $`-1`$ であることは絶対にありません。したがって必ず $`0`$ 以上である側から先に $`1`$ を引く順序を選べ、1手ごとのすべての基本移動で全マス $`\ge -1`$ が保たれます。

### Lean 4 による形式検証

[`lean/`](lean/) に **Lean 4.19.0**（標準ライブラリ `Std` のみ使用）による完全な形式化を収録しています。未証明の仮定（`sorry`）や独自公理は一切なく、主定理 [`MinusOne.Connectivity.generate_replay`](lean/Connectivity.lean#L112-L114) と予想14の系 [`MinusOne.Connectivity.conjecture14`](lean/Connectivity.lean#L116-L118) の依存公理は Lean 標準の `[propext, Classical.choice, Quot.sound]` のみです。仕様定義約40行と Yoshida–Barnhill 原論文の一対一照合は [`docs/specification-audit.md`](docs/specification-audit.md) を参照してください。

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

[`audit/`](audit/) には Python 3 標準ライブラリのみで動作する経路生成器、独立した証明書検査器 `check.py`、および Lean が実際に計算した移動列を `check.py` に通して検証する `check_lean.py` があります（詳細は [`audit/README.md`](audit/README.md)）：

```sh
cd audit
python3 -B check.py example.json example.moves.json
python3 -B exercise.py
python3 -B check_lean.py example.json
```

### ディレクトリ構成

- [`paper/elementary-draft.pdf`](paper/elementary-draft.pdf) · [`paper/elementary-draft.tex`](paper/elementary-draft.tex) — 日本語解説草稿（中学・高校生向けトップダウン完全証明・独立した第4節/第5節つき）
- [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex) · [`paper/references.bib`](paper/references.bib) — 英語論文版（トップダウン構成・図解・独立2Dモジュール・$`5 \times 5 \times 5`$ 障害定理・Lean 4 解説）
- [`docs/proof.md`](docs/proof.md) — 数学的証明の要約ノート（日英併記）
- [`docs/specification-audit.md`](docs/specification-audit.md) — Yoshida–Barnhill 予想14と Lean 仕様定義の項目別照合記録（日英併記）
- [`lean/`](lean/) — Lean 4.19.0 による形式証明および実行可能な経路生成器
- [`audit/`](audit/) — Python 参照実装、独立証明書検査器、Lean 再生ブリッジ、$`5 \times 5 \times 5`$ 例題
- [`notes/`](notes/) — 導出過程の研究ノートアーカイブ（$`4 \times 4 \times 4`$ のマルコフ基底15型による別検証、各種グラフクラス、形式化ログ等）

---

## References / 参考文献

1. **Ruriko Yoshida and David Barnhill (2024).** *Connecting Tables by Allowing Negative Cell Counts.* Journal of Statistical Theory and Practice, **18**(3), Article 28. DOI: [`10.1007/s42519-024-00381-8`](https://doi.org/10.1007/s42519-024-00381-8) · Preprint: [`arXiv:2205.07167`](https://arxiv.org/abs/2205.07167).
   - Formulates **Conjecture 14** ($`I, J, K > 3`$ under the no-three-way interaction model with $`Z(i, j, k) \ge -1`$) and establishes the $`2 \times J \times K`$ (Theorem 13) and $`3 \times 4 \times K`$ (Proposition 11) cases. / 予想14の出典（および $`2 \times J \times K`$・$`3 \times 4 \times K`$ の証明）。
2. **Félix Almendra-Hernández, Jesús A. De Loera, and Sonja Petrović (2024).** *Markov Bases: A 25 Year Update.* Journal of the American Statistical Association, **119**(546), 1667–1682. DOI: [`10.1080/01621459.2024.2310181`](https://doi.org/10.1080/01621459.2024.2310181).
   - Comprehensive survey (§4) of Markov bases, degree obstructions, and state-space relaxations allowing negative cell counts. / マルコフ基底の複雑性と負値緩和サンプリングに関する総説（§4）。
3. **Persi Diaconis and Bernd Sturmfels (1998).** *Algebraic Algorithms for Sampling from Conditional Distributions.* The Annals of Statistics, **26**(1), 363–397. DOI: [`10.1214/aos/1030563990`](https://doi.org/10.1214/aos/1030563990).
   - Introduces Markov bases and fiber graphs for log-linear contingency table models. / マルコフ基底とファイバーグラフの原典。
4. **Jesús A. De Loera and Shmuel Onn (2006).** *Markov bases of three-way tables are arbitrarily complicated.* Journal of Symbolic Computation, **41**(2), 173–181. DOI: [`10.1016/j.jsc.2005.04.010`](https://doi.org/10.1016/j.jsc.2005.04.010).
   - Proves that nonnegative Markov bases for three-way tables with fixed two-way sums require moves of arbitrarily large degree, motivating $`-1`$ relaxation with $`2 \times 2 \times 2`$ moves. / 非負途中表のみでは三元表のマルコフ基底が任意に複雑化することの証明。
5. **Florentina Bunea and Julian Besag (2000).** *MCMC in $`I \times J \times K`$ contingency tables.* In *Monte Carlo Methods* (N. Madras, ed.), Fields Institute Communications, Vol. **26**, pp. 25–36, American Mathematical Society.
   - Early investigation of MCMC with basic $`2 \times 2 \times 2`$ moves allowing $`-1`$ entries and connectivity for $`2 \times J \times K`$ tables. / 基本移動に $`-1`$ セルを許す MCMC と二層表の連結性の先駆的研究。
6. **Yuguo Chen, Ian H. Dinwoodie, Adrian Dobra, and Mark Huber (2005).** *Lattice points, contingency tables, and sampling.* In *Integer Points in Polyhedra — Geometry, Number Theory, Algebra, Optimization*, Contemporary Mathematics, Vol. **374**, pp. 65–78, American Mathematical Society.
   - Studies lattice-basis moves and state-space relaxation allowing cell counts down to $`-1`$. / 格子基底と $`-1`$ 緩和によるファイバー探索の研究。
7. **Yuguo Chen, Ian H. Dinwoodie, and Ruriko Yoshida (2009).** *Markov Chains, Quotient Ideals, and Connectivity with Positive Margins.* In *Algebraic and Geometric Methods in Statistics* (P. Gibilisco et al., eds.), pp. 101–112, Cambridge University Press.
   - Algebraic criteria relating strict positivity of margins to connectivity under $`-1`$ relaxation. / 正値周辺和ファイバーと $`-1`$ 緩和連結性のイデアル論的特徴付け。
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
