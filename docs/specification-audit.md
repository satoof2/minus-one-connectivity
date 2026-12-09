# Formal Specification Audit Against Yoshida–Barnhill Conjecture 14 / Yoshida–Barnhill 予想14との形式仕様照合

[English](#english) | [日本語](#日本語)

---

## English

### Overview

A machine-checked proof guarantees that the conclusion follows without gaps from the formalized definitions and axioms. To verify that the formal theorem resolves the intended mathematical problem, one inspects the **specification layer** — roughly 40 lines across [`../lean/MinusOne.lean`](../lean/MinusOne.lean) (lines 5–37 and 62–65), [`../lean/PrefixModel.lean`](../lean/PrefixModel.lean) (lines 8–13), and [`../lean/Connectivity.lean`](../lean/Connectivity.lean) (lines 112–118).

We audited every definition (including Lean 4 kernel-elaborated terms under `set_option pp.explicit true`) against the verbatim LaTeX source of:

> Ruriko Yoshida and David Barnhill, *"Connecting Tables by Allowing Negative Cell Counts"*, Journal of Statistical Theory and Practice **18**, Article 28 (2024), DOI: [`10.1007/s42519-024-00381-8`](https://doi.org/10.1007/s42519-024-00381-8) (Preprint: [`arXiv:2205.07167v2`](https://arxiv.org/abs/2205.07167)).

**Conclusion:** The Lean specification is **logically equivalent, without extra hypotheses, degenerate coercions, or omitted checks**, to Conjecture 14 of Yoshida and Barnhill (and `generate_replay` proves the stronger statement holding for all $I, J, K \in \mathbb{N}$ without requiring $I, J, K > 3$).

---

### Verbatim Paper Definitions (`arXiv:2205.07167v2`)

1. **No-three-way interaction fiber $\mathcal{F}_{A,b}$** (§2, lines 213–217, 257–279):
   For discrete levels $\{1, \dots, I\} \times \{1, \dots, J\} \times \{1, \dots, K\}$ and an observed table $\mathbf{n} \in \mathbb{Z}_{\ge 0}^{IJK}$ with margin vector $b = A\mathbf{n}$ under $\lambda_{ijk}^{XYZ} = 0$,
   $$\mathcal{F}_{A,b} = \left\{ \mathbf{u} \in \mathbb{Z}_{\ge 0}^{IJK} \;\middle|\; \forall j,k,\ \sum_{i=1}^I u_{ijk} = \sum_{i=1}^I n_{ijk};\ \forall i,k,\ \sum_{j=1}^J u_{ijk} = \sum_{j=1}^J n_{ijk};\ \forall i,j,\ \sum_{k=1}^K u_{ijk} = \sum_{k=1}^K n_{ijk} \right\}.$$
   (One-way margins and the grand total are linear combinations of the two-way margins, so $Au = An$ depends only on equality of all three two-way margins. No structural zeros are imposed.)
2. **Basic move of a $2 \times 2 \times 2$ minor** (§2, Definition 4, lines 333–351):
   For $1 \le i, i' \le I$, $1 \le j, j' \le J$, $1 \le k, k' \le K$ with $i \neq i'$, $j \neq j'$, $k \neq k'$, the basic move $m = (i, i'; j, j'; k, k')$ has $+1$ at $(i,j,k), (i,j',k'), (i',j',k), (i',j,k')$, $-1$ at $(i,j',k), (i,j,k'), (i',j,k), (i',j',k')$, and $0$ elsewhere. Since $-(i,i'; j,j'; k,k') = (i',i; j,j'; k,k')$, the set $\mathcal{M}$ of Definition 4 moves satisfies $\pm \mathcal{M} = \mathcal{M}$.
3. **Connectivity allowing $X_{ijk} \ge -1$** (§3 Theorem 6 proof, lines 385–393; §4 Proposition 12 proof, lines 646–653; Remark 9, lines 595–602):
   Defined as connectivity of $\mathcal{F}_{A,b}$ inside the relaxed fiber graph $\mathcal{G}(\bar{\mathcal{F}}_{A,b}, \mathcal{M})$, where
   $$\bar{\mathcal{F}}_{A,b} := \{ u \in \mathbb{Z}^{IJK} : Au = b,\ u \ge -\mathbb{I} \}.$$
   Remark 9 explicitly notes that multiple cells (at least three in their $3 \times 4 \times 6$ example) must be allowed to be $-1$ simultaneously.
4. **Conjecture 14** (§6, lines 871–875):
   > *"Consider a three way $I \times J \times K$ \[printed $I \times J \times J$ in `arxiv.tex` line 872, a typo clarified by the immediately preceding line 870 and following $K > 3$\] contingency table $X_{ijk}$ for $I > 3, J > 3, K > 3$ under the no-three-way interaction model. If we allow $X_{ijk} \geq -1$, then all moves of $2 \times 2 \times 2$ minors connect all tables in $\mathcal{F}_{A,b}$, where $A$ is a design matrix for the model and $b$ is a vector of margins computed from the observed table."*

---

### Line-by-Line Correspondence Table

| Yoshida–Barnhill Concept | Lean 4 Specification | Equivalence & Kernel Audit |
|---|---|---|
| Table space $\mathbb{Z}^{I \times J \times K}$ (no structural zeros) | `abbrev Table (I J K : Nat) := Fin I → Fin J → Fin K → Int` ([`MinusOne.lean:5`](../lean/MinusOne.lean#L5)) | `Fin n` bijects with $\{1, \dots, n\}$ via $+1$. Codomain is unbounded `Int` ($\mathbb{Z}$), avoiding truncated `Nat` subtraction. Total over all $(i,j,k)$ with no structural zeros. |
| Ordered distinct index pairs $(i, i')$, $i \neq i'$ | `structure Pair (n : Nat)` with `pos neg : Fin n` and `distinct : pos ≠ neg` ([`MinusOne.lean:7-10`](../lean/MinusOne.lean#L7-L10)) | Unordered orientation is not restricted (`pos < neg` is not required), so swapping `pos` and `neg` negates the move. `pos ≠ neg ↔ pos.val ≠ neg.val`. |
| $2 \times 2 \times 2$ basic move $(i,i'; j,j'; k,k')$ | `Move`, `pulse`, `Move.apply` ([`MinusOne.lean:12-23`](../lean/MinusOne.lean#L12-L23)) | Kernel elaboration uses `@HSub.hSub Int` on `@Fin.val`: `pulse p ↑idx` equals $+1$ at `p.pos`, $-1$ at `p.neg`, and $0$ elsewhere. The product `pulse m.row ↑i * pulse m.col ↑j * pulse m.layer ↑k` matches Definition 4 cell-for-cell, and `{m.apply} = \pm \mathcal{M}$. |
| Uniform lower bound $\forall i,j,k,\ X_{ijk} \ge -1$ | `def Safe (x : Table I J K) := ∀ i j k, -1 ≤ x i j k` ([`MinusOne.lean:24`](../lean/MinusOne.lean#L24)) | Kernel elaboration `@LE.le Int Int.instLEInt (-1) (x i j k)`. Imposes $x_{ijk} \ge -1$ on all cells with no cap on how many cells equal $-1$ simultaneously, matching $\bar{\mathcal{F}}_{A,b}$. |
| Path in $\mathcal{G}(\bar{\mathcal{F}}_{A,b}, \mathcal{M})$ | `replay` ([`MinusOne.lean:28-30`](../lean/MinusOne.lean#L28-L30)), `Valid`, `replay_spec` (lines 32–60) | For $x_0 = x$ and $x_{t+1} = m_t.\text{apply}(x_t)$, `replay x ms = some y` holds iff `Safe x_t` holds for **every** $t \in \{0, \dots, L\}$ (start, all intermediate tables, and target) and $x_L = y$. By `margins` ([`MinusOne.lean:93-106`](../lean/MinusOne.lean#L93-L106)), $A x_t = A x_0 = b$ for all $t$, so every $x_t \in \bar{\mathcal{F}}_{A,b}$. |
| Axis summation $\sum_{t=1}^n f(t)$ | `def axisSum : (n : Nat) → (Fin n → Int) → Int` ([`MinusOne.lean:62-65`](../lean/MinusOne.lean#L62-L65)) | Sums `f` recursively over `0, …, n-1` via `Fin.castSucc` and `Fin.last n`, returning $0$ when $n = 0$. |
| Nonnegativity $u \in \mathbb{Z}_{\ge 0}^{IJK}$ | `def Nonnegative (x : Table I J K) := ∀ i j k, 0 ≤ x i j k` ([`PrefixModel.lean:8`](../lean/PrefixModel.lean#L8)) | Exact match for $\mathbb{Z}_{\ge 0}^{I \times J \times K}$. |
| Membership in a common fiber $x, y \in \mathcal{F}_{A,b}$ | `def SameMargins (x y : Table I J K)` ([`PrefixModel.lean:10-13`](../lean/PrefixModel.lean#L10-L13)) | Equality of all three families of two-way margins ($\forall j,k$; $\forall i,k$; $\forall i,j$). Pairwise connectivity of $\mathcal{F}_{A,b}$ for every margin vector $b = A\mathbf{n}$ of an observed nonnegative table $\mathbf{n}$ is logically equivalent to connecting every pair $x, y$ satisfying `Nonnegative x`, `Nonnegative y`, and `SameMargins x y`. |
| Conjecture 14 ($I, J, K > 3$) and general theorem | `conjecture14` and `generate_replay` ([`Connectivity.lean:112-118`](../lean/Connectivity.lean#L112-L118)) | `3 < I → 3 < J → 3 < K` directly encodes $I, J, K > 3$, concluding `∃ ms, replay x ms = some y` from `generate_replay` (which removes the dimension bounds altogether). |

### Axiom Footprint

Running `#print axioms` on `MinusOne.Connectivity.generate_replay` and `MinusOne.Connectivity.conjecture14` in a clean build reports only Lean's three standard foundational axioms:

```text
[propext, Classical.choice, Quot.sound]
```

Neither `sorryAx`, `Lean.ofReduceBool` (`native_decide`), nor any user-declared axiom appears in the dependency graph.

---

## 日本語

### 概要

定理証明支援系による検証では、定義から結論への推論に一切のギャップがないことがカーネルによって保証されます。その形式定理が元の数学的問題を正しく解決していることを確認するために、**仕様定義層**（[`../lean/MinusOne.lean`](../lean/MinusOne.lean) 5〜37行・62〜65行、[`../lean/PrefixModel.lean`](../lean/PrefixModel.lean) 8〜13行、[`../lean/Connectivity.lean`](../lean/Connectivity.lean) 112〜118行の計約40行）を Yoshida–Barnhill 論文（`arXiv:2205.07167v2` TeX 原文および *J. Stat. Theory Pract.* **18**:28, 2024）と一項目ずつ照合しました。

**結論：** Lean 側の仕様定義には暗黙の追加仮定、型変換による退化、移動方向の制限、途中表検査の漏れはいずれも存在せず、**Yoshida–Barnhill 予想14（構造的ゼロなし・全セル $-1$ 許容の三元交互作用なしモデル）と厳密に同値**です（主定理 `generate_replay` はさらに軸長条件 $I, J, K > 3$ を外した任意の $I, J, K \in \mathbb{N}$ で成立します）。

---

### 項目別照合表

| Yoshida–Barnhill の定義 | Lean 4 の仕様定義 | 同値性・カーネル展開の確認結果 |
|---|---|---|
| 表の空間 $\mathbb{Z}^{I \times J \times K}$（構造的ゼロなし） | `abbrev Table (I J K : Nat) := Fin I → Fin J → Fin K → Int`（[`MinusOne.lean:5`](../lean/MinusOne.lean#L5)） | `Fin n` は $\{1, \dots, n\}$ と $+1$ シフトで一対一対応。値域は任意精度整数 `Int`（$\mathbb{Z}$）で、`Nat` 減算の切り捨て等は一切入らない。全セルで定義された全域関数であり構造的ゼロを含まない。 |
| 相異なる添字の順序対 $(i, i')$, $i \neq i'$ | `structure Pair (n : Nat)`：`pos neg : Fin n`, `distinct : pos ≠ neg`（[`MinusOne.lean:7-10`](../lean/MinusOne.lean#L7-L10)） | `pos < neg` を課さない順序対であるため、`pos` と `neg` の入れ替えにより逆向きの移動を表現できる。`pos ≠ neg ↔ pos.val ≠ neg.val`。 |
| $2 \times 2 \times 2$ 基本移動 $(i,i'; j,j'; k,k')$（Definition 4） | `Move`, `pulse`, `Move.apply`（[`MinusOne.lean:12-23`](../lean/MinusOne.lean#L12-L23)） | `pp.explicit true` で確認した通り、`pulse` は `Int` 上の減算で `pos` に $+1$、`neg` に $-1$、他に $0$ を返す。3軸の積は原論文 Definition 4 の8セルの $\pm 1$ 配置・他セル $0$ と完全一致し、`{m.apply} = \pm\mathcal{M}$ となる。 |
| 全セルの下限条件 $\forall i,j,k,\ X_{ijk} \ge -1$ | `def Safe (x : Table I J K) := ∀ i j k, -1 ≤ x i j k`（[`MinusOne.lean:24`](../lean/MinusOne.lean#L24)） | `@LE.le Int Int.instLEInt (-1) (x i j k)`。同時に $-1$ となるセル数の上限を設けず一様に $-1$ 以上を課しており、原論文の $\bar{\mathcal{F}}_{A,b} = \{u \in \mathbb{Z}^{IJK} : Au = b,\ u \ge -\mathbb{I}\}$（および Remark 9）と一致する。 |
| 緩和ファイバーグラフ $\mathcal{G}(\bar{\mathcal{F}}_{A,b}, \mathcal{M})$ 上の経路 | `replay`（[`MinusOne.lean:28-30`](../lean/MinusOne.lean#L28-L30)）、`Valid`, `replay_spec`（32〜60行） | `replay x ms = some y` は、始点・すべての途中表・終点の全状態で `Safe` を満たし、かつ最終表が `y` に一致することと同値。各手の三周辺和保存は `margins`（[`MinusOne.lean:93-106`](../lean/MinusOne.lean#L93-L106)）で証明されており、全状態が $\bar{\mathcal{F}}_{A,b}$ に留まる。 |
| 軸方向の総和 | `def axisSum : (n : Nat) → (Fin n → Int) → Int`（[`MinusOne.lean:62-65`](../lean/MinusOne.lean#L62-L65)） | `Fin.castSucc` と `Fin.last n` による再帰で軸上の全 $n$ 要素の和 $\sum_{t=0}^{n-1} f(t)$ に一致する。 |
| 観測ファイバーの非負条件 $u \in \mathbb{Z}_{\ge 0}^{IJK}$ | `def Nonnegative (x : Table I J K) := ∀ i j k, 0 ≤ x i j k`（[`PrefixModel.lean:8`](../lean/PrefixModel.lean#L8)） | 全セルの非負整数条件 $\mathbb{Z}_{\ge 0}^{I \times J \times K}$ と一致。 |
| 三元交互作用なしモデルの同一ファイバー条件 $x, y \in \mathcal{F}_{A,b}$ | `def SameMargins (x y : Table I J K)`（[`PrefixModel.lean:10-13`](../lean/PrefixModel.lean#L10-L13)） | 三種類の二次周辺和の一致（一次周辺和・総和はその部分和として一意に定まる）。観測非負表 $\mathbf{n}$ から定まる任意のファイバー $\mathcal{F}_{A, A\mathbf{n}}$ 内の全表が結ばれることは、非負かつ `SameMargins x y` を満たす任意の2表 `x, y` が結ばれることと論理的に同値。 |
| 予想14（$I, J, K > 3$）と一般定理 | `conjecture14` および `generate_replay`（[`Connectivity.lean:112-118`](../lean/Connectivity.lean#L112-L118)） | `3 < I → 3 < J → 3 < K` が $I, J, K > 3$ を表し、`∃ ms, replay x ms = some y` を導く（原論文 TeX 872行の `I \times J \times J` は直前870行・直後 `K > 3` より `I \times J \times K` の誤植）。 |

### 依存公理の検査

クリーンビルド環境における `#print axioms` の出力は、`generate_replay`・`conjecture14` のいずれも Lean 標準の3公理のみです：

```text
[propext, Classical.choice, Quot.sound]
```

`sorryAx`、独自公理、`native_decide`（`Lean.ofReduceBool`）への依存はありません。
