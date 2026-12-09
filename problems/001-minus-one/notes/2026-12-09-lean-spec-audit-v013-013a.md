# V-013　Lean 仕様定義と Yoshida–Barnhill 予想14の照合監査

対象仕様は [MinusOne.lean](../lean/MinusOne.lean)（5〜35行および `SameMargins` が参照する 62〜65行の `axisSum`）、[PrefixModel.lean](../lean/PrefixModel.lean)（8〜13行）、および最終定理を置く [Connectivity.lean](../lean/Connectivity.lean)（112〜118行）。比較対象は Ruriko Yoshida and David Barnhill, *"Connecting Tables with Allowing Negative Cell Counts"*, `arXiv:2205.07167v2`（2023年1月23日版 TeX 原文；公刊版 *"Connecting Tables by Allowing Negative Cell Counts"*, *Journal of Statistical Theory and Practice* 18:28, 2024, DOI: `10.1007/s42519-024-00381-8`）。

結論として、**Lean 側の仕様定義は Yoshida–Barnhill 予想14（構造的ゼロなし・全セル `−1` 許容の三元交互作用なしモデル）の数学的定義と過不足なく一致する**（さらに `generate_replay` は軸長制限 $I, J, K > 3$ を外した任意の $I, J, K \in \mathbb{N}$ で成立する強い形になっている）。

---

## 1. 原論文の定義と予想14の原文

`arXiv:2205.07167v2`（`arxiv.tex`）における定義は以下の通り。

1. **ファイバー $\mathcal{F}_{A,b}$ と三元交互作用なしモデル**（§2, 213〜217行・257〜279行）
   - 一般の $b$-ファイバー: $\mathcal{F}_{A,b} := \{ u \in \mathbb{Z}_{\ge 0}^d : A u = b \}$。
   - 三元分割表（水準 $X \in \{1,\dots,I\}$, $Y \in \{1,\dots,J\}$, $Z \in \{1,\dots,K\}$）の三元交互作用なしモデル（$\lambda_{ijk}^{XYZ} = 0$）における観測表 $\mathbf{n} \in \mathbb{Z}_{\ge 0}^{IJK}$ のファイバー（275〜277行；原文の和の上限記号 $m,n,l$ は文脈および Example 3 より $I,J,K$）:
     $$\mathcal{F}_{A,b} = \left\{ \mathbf{u} \in \mathbb{Z}_{\ge 0}^{IJK} \;\middle|\; \forall j,k,\ \sum_{i=1}^I u_{ijk} = \sum_{i=1}^I n_{ijk};\ \forall i,k,\ \sum_{j=1}^J u_{ijk} = \sum_{j=1}^J n_{ijk};\ \forall i,j,\ \sum_{k=1}^K u_{ijk} = \sum_{k=1}^K n_{ijk} \right\}.$$
   - 一次周辺和と総和は二次周辺和の部分和として一意に定まるため、計画行列 $A$ に一次周辺和・総和の冗長行を含めても含めなくても $Au = An$ の同値関係は変わらない。構造的ゼロは課されていない。

2. **基本移動（$2 \times 2 \times 2$ 小行列式移動）**（§2 Definition 4, 333〜351行；ファイバーグラフ 219〜225行）
   - $1 \le i, i' \le I$, $1 \le j, j' \le J$, $1 \le k, k' \le K$ かつ $i \neq i'$, $j \neq j'$, $k \neq k'$ に対し、基本移動 $m = (i,i'; j,j'; k,k')$ は次の8セルのみ非零で他はすべて $0$ の $I \times J \times K$ 整数表:
     - 行 $i$: $(j,k) \mapsto +1,\ (j',k) \mapsto -1,\ (j,k') \mapsto -1,\ (j',k') \mapsto +1$
     - 行 $i'$: $(j,k) \mapsto -1,\ (j',k) \mapsto +1,\ (j,k') \mapsto +1,\ (j',k') \mapsto -1$
   - ファイバーグラフの辺は $(u - v) \in \pm \mathcal{M}$ で定義されるが、$-(i,i'; j,j'; k,k') = (i',i; j,j'; k,k')$ なので Definition 4 の集合 $\mathcal{M}$ 自体が符号反転で閉じている（$\pm \mathcal{M} = \mathcal{M}$）。

3. **セル値 $-1$ を許す連結性**（§3 Theorem 6 証明 385〜393行・§4 Proposition 12 証明 646〜653行・Remark 9 595〜602行）
   - 緩和された状態空間を
     $$\bar{\mathcal{F}}_{A,b} := \{ u \in \mathbb{Z}^{IJK} : Au = b,\ u \ge -\mathbb{I} \} = \{ u \in \mathbb{Z}^{IJK} : Au = b,\ \forall i,j,k,\ u_{ijk} \ge -1 \}$$
     と定義し、$\mathcal{F}_{A,b}$ の任意の表同士が $\mathcal{G}(\bar{\mathcal{F}}_{A,b}, \mathcal{M})$ 上の有限道で結ばれることを「$X_{ijk} \ge -1$ を許して基本移動が $\mathcal{F}_{A,b}$ のすべての表を結ぶ」と定義している。
   - Remark 9 で「1セルだけ $-1$ を許すのでは結べず、少なくとも3セルで $-1$ を許す必要がある」と明記されており、同時に複数（任意個数）のセルが $-1$ になる途中表が許容される。

4. **予想14（Conjecture 14）原文**（§6, 871〜875行）
   > Consider a three way $I \times J\times J$ \[※直前の870行・667行および直後の $K>3$ より $I \times J \times K$ の誤植\] contingency table $X_{ijk}$ for $I > 3, \, J > 3, \, K>3$ under the no-three-way interaction model. If we allow $X_{ijk} \geq -1$, then all moves of $2\times 2\times 2$ minors connect all tables in $\mathcal{F}_{A, b}$, where $A$ is a design matrix for the model and $b$ is a vector of margins computed from the observed table.

---

## 2. Lean 仕様との項目別対応表

`set_option pp.explicit true` による Lean カーネル展開結果も含めて確認した。

| 数学的概念（Yoshida–Barnhill） | Lean 定義（該当箇所） | 一致・同値性の根拠と境界条件の点検 |
|---|---|---|
| 表の空間 $\mathbb{Z}^{I \times J \times K}$（$1 \le i \le I$ 等、構造的ゼロなし） | `abbrev Table (I J K : Nat) := Fin I → Fin J → Fin K → Int`（[MinusOne.lean:5](../lean/MinusOne.lean#L5)） | `Fin n` は $\{0, \dots, n-1\}$ と $\{1, \dots, n\}$ の全単射（$+1$ シフト）。値域は任意精度整数 `Int`（$\mathbb{Z}$）であり、`Nat` 減算の丸め込み等は発生しない。全 $(i,j,k)$ で定義された全域関数であり構造的ゼロを含まない。 |
| 異なる2添字の順序対 $(i, i')$, $i \neq i'$ | `structure Pair (n : Nat)`：`pos : Fin n`, `neg : Fin n`, `distinct : pos ≠ neg`（[MinusOne.lean:7-10](../lean/MinusOne.lean#L7-L10)） | `pos < neg` の制限を置かず順序対全体を許すため、`pos` と `neg` の入れ替えで逆向きの移動を表せる。`Fin.ext` により `pos ≠ neg ↔ pos.val ≠ neg.val`。 |
| 基本移動 $(i,i'; j,j'; k,k')$ と符号配置 | `Move`, `pulse`, `Move.apply`（[MinusOne.lean:12-23](../lean/MinusOne.lean#L12-L23)） | カーネル展開で `pulse p (@Fin.val n idx)` は `Int` 上の減算 `(if idx.val = p.pos.val then 1 else 0) - (if idx.val = p.neg.val then 1 else 0)`。`p.pos ≠ p.neg` より `p.pos` で $+1$、`p.neg` で $-1$、他で $0$。3軸の積 `pulse m.row ↑i * pulse m.col ↑j * pulse m.layer ↑k` は Definition 4 の8セルの符号 $\pm 1$ および残り全セル $0$ と完全に一致する。また $\pm\mathcal{M} = \{m.\text{apply} \mid m : \text{Move } I\ J\ K\}$ が成り立つ。 |
| 下限条件 $\forall i,j,k,\ X_{ijk} \ge -1$ | `def Safe (x : Table I J K) := ∀ i j k, -1 ≤ x i j k`（[MinusOne.lean:24](../lean/MinusOne.lean#L24)） | カーネル展開で `@LE.le Int Int.instLEInt (-1) (x i j k)`。全セルに一様に整数下限 $-1$ を課し、同時に何個のセルが $-1$ をとるかも制限しない（原論文の $\bar{\mathcal{F}}_{A,b}$ と一致）。 |
| 緩和ファイバー上の有限経路 | `replay`（[MinusOne.lean:28-30](../lean/MinusOne.lean#L28-L30)）、`Valid` と `replay_spec`（32〜60行） | `ms = [m₀, …, m_{L-1}]` に対し $x_0 = x$, $x_{t+1} = m_t.\text{apply}(x_t)$ とおくと、`replay x ms = some y` は「すべての $t \in \{0, \dots, L\}$（始点・全途中表・終点）で `Safe x_t` が成り立ち、かつ $x_L = y$」と同値。さらに [MinusOne.lean:93-106](../lean/MinusOne.lean#L93-L106) の `margins` 定理により各手で三種類の二次周辺和が不変なので、すべての $x_t$ が $\bar{\mathcal{F}}_{A,b}$ に属する。 |
| 軸方向の総和 $\sum_{t=1}^n f(t)$ | `def axisSum : (n : Nat) → (Fin n → Int) → Int`（[MinusOne.lean:62-65](../lean/MinusOne.lean#L62-L65)） | `n = 0` で `0`、`n + 1` で `0, …, n-1`（`castSucc`）の和に `n`（`Fin.last n`）を加える再帰であり、$\sum_{t=0}^{n-1} f(t)$ に一致する。 |
| 観測ファイバーの非負条件 $u \in \mathbb{Z}_{\ge 0}^{IJK}$ | `def Nonnegative (x : Table I J K) := ∀ i j k, 0 ≤ x i j k`（[PrefixModel.lean:8](../lean/PrefixModel.lean#L8)） | 全セル `0 ≤ x i j k`（`Int` 上の非負性）で $\mathbb{Z}_{\ge 0}^{IJK}$ と一致。 |
| 同一ファイバー条件 $x, y \in \mathcal{F}_{A,b}$（観測表から計算された周辺和 $b$ の共有） | `def SameMargins (x y : Table I J K)`（[PrefixModel.lean:10-13](../lean/PrefixModel.lean#L10-L13)） | 第1軸和（$\forall j,k$）、第2軸和（$\forall i,k$）、第3軸和（$\forall i,j$、`x i j` は部分適用 `fun k => x i j k`）の三種類の二次周辺和の一致。観測表 $\mathbf{n} \in \mathbb{Z}_{\ge 0}^{IJK}$ から $b = A\mathbf{n}$ を定めたときの「任意の $x, y \in \mathcal{F}_{A,b}$ が結ばれる」という主張は、「`Nonnegative x`・`Nonnegative y`・`SameMargins x y` を満たす任意の $x, y$ が結ばれる」ことと論理的に完全同値（順方向は $Ax = b = Ay$、逆方向は観測表として $\mathbf{n} := x$ をとればよい）。 |
| 予想14の軸長条件 $I > 3, J > 3, K > 3$ と連結性 | `conjecture14`（[Connectivity.lean:116-118](../lean/Connectivity.lean#L116-L118)）および一般定理 `generate_replay`（112〜114行） | `3 < I`、`3 < J`、`3 < K` は自然数上で $I \ge 4, J \ge 4, K \ge 4$（すなわち $I > 3, J > 3, K > 3$）そのもの。結論 `∃ ms, replay x ms = some y` は $\mathcal{G}(\bar{\mathcal{F}}_{A,b}, \mathcal{M})$ における $x$ から $y$ への道の存在に一致する。なお `generate_replay` は $I, J, K$ に下限を課さず成立する（いずれかの軸長が $0$ または $1$ の場合は二次周辺和一致から $x = y$ が従い空移動列 `[]` で成立）。 |

---

## 3. 監査で判明したこと・残った論点・次の手順

- **判明したこと**:
  1. [MinusOne.lean](../lean/MinusOne.lean)（5〜35行、62〜65行）・[PrefixModel.lean](../lean/PrefixModel.lean)（8〜13行）・[Connectivity.lean](../lean/Connectivity.lean)（112〜118行）の仕様定義には、暗黙の追加仮定、型変換による退化、符号や添字の制限、途中表検査の漏れはいずれも存在せず、Yoshida–Barnhill（`arXiv:2205.07167v2` / *JSTP* 2024）の予想14と厳密に同値である。
  2. 原論文の Conjecture 14 本文（`arxiv.tex` 872行）には `I \times J \times J` という軽微な誤植（直後の `I > 3, J > 3, K > 3` と 870行から `I \times J \times K` が意図）があるが、Lean 側の `Table I J K`（`3 < I`, `3 < J`, `3 < K`）がその意図通りの一般形を捉えている。
- **残った論点**:
  - 2024年5月の公刊版（DOI: `10.1007/s42519-024-00381-8`）以降に予想14を解決した別文献が出版・プレプリント公開されていないかの最終文献調査（今回検索した範囲では未決着のまま引用されている）。
  - 本リポジトリ内の整理として、[verification.md](../verification.md) の `V-002`（全セル `−1` 緩和で連結性を妨げる条件）を「構造的ゼロなしモデルでは V-013 により障害なし」と更新するか。
- **次に試す具体的な手順**:
  1. 論文・対外公開用にまとめる場合は、本ノートの第2節の対応表をそのまま「形式仕様の監査記録」として添付できる。
  2. 研究を次の段階に進める場合は、構造的ゼロを入れたときに初めて現れる連結性の障害（[problems/002-structural-zeros/problem.md](../../002-structural-zeros/problem.md)）または上限付き表（[problems/003-bounded-tables/problem.md](../../003-bounded-tables/problem.md)）へ移行する。
