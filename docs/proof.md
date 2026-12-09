# Constructive Proof of −1 Relaxation Connectivity / −1 緩和連結性の構成的証明

[English](#english) | [日本語](#日本語)

---

## English

### Main Theorem

**Theorem 1.** *Let $I, J, K \in \mathbb{N}$, and let $X, Y \in \mathbb{Z}_{\ge 0}^{I \times J \times K}$ be two three-way nonnegative integer tables with identical two-way margins along all three axes:*

$$\forall j, k,\ \sum_{i=1}^I X_{ijk} = \sum_{i=1}^I Y_{ijk}; \qquad \forall i, k,\ \sum_{j=1}^J X_{ijk} = \sum_{j=1}^J Y_{ijk}; \qquad \forall i, j,\ \sum_{k=1}^K X_{ijk} = \sum_{k=1}^K Y_{ijk}.$$

*Then there exists a finite sequence of $2 \times 2 \times 2$ basic moves transforming $X$ into $Y$ such that every intermediate table $Z$ satisfies $Z_{ijk} \ge -1$ for all $(i, j, k)$.*

Here a **$2 \times 2 \times 2$ basic move** $(i, i'; j, j'; k, k')$ chooses distinct indices $i \neq i'$, $j \neq j'$, $k \neq k'$ and adds $\pm 1$ with alternating signs $(\mathbf{1}_{r=i} - \mathbf{1}_{r=i'})(\mathbf{1}_{c=j} - \mathbf{1}_{c=j'})(\mathbf{1}_{l=k} - \mathbf{1}_{l=k'})$ to the eight cells of the corresponding $2 \times 2 \times 2$ subtable. Restricting Theorem 1 to $I, J, K > 3$ yields **Conjecture 14** of Yoshida and Barnhill (2024; `arXiv:2205.07167`).

If $\min(I, J, K) \le 1$, equality of two-way margins immediately implies $X = Y$, so the empty sequence connects $X$ to $Y$. Assume henceforth $I, J, K \ge 2$ (though the argument below applies verbatim for all $I, J, K$).

---

### 1. Zero-Sum Rounding of Cumulative Layer Differences

Write $X_k, Y_k \in \mathbb{Z}_{\ge 0}^{I \times J}$ for layer $k \in \{1, \dots, K\}$, set $D_k := Y_k - X_k$, and define the cumulative layer differences

$$P_\ell := \sum_{k=1}^\ell D_k \qquad (\ell = 0, 1, \dots, K).$$

By equality of the $XZ$- and $YZ$-margins, each $D_k$ — and therefore each $P_\ell$ — has all row sums and column sums equal to $0$. By equality of the $XY$-margins, $P_0 = P_K = 0$.

**Lemma 1 (Zero-sum matrix rounding).** *For any real matrix $R \in \mathbb{R}^{I \times J}$ whose row sums and column sums are integers (here $0$), there exists an integer matrix $Q \in \mathbb{Z}^{I \times J}$ with the same row and column sums such that $\lfloor R_{ij} \rfloor \le Q_{ij} \le \lceil R_{ij} \rceil$ (in particular, $|Q_{ij} - R_{ij}| < 1$) for all $(i, j)$.*

*Proof.* Form the bipartite graph on rows and columns containing an edge $(i, j)$ whenever $R_{ij} \notin \mathbb{Z}$. Because every row sum and column sum of $R$ is an integer, no vertex can have degree $1$ in this fractional graph. While at least one non-integral entry remains, the graph contains an even simple cycle; pushing flow alternately by $\pm \varepsilon$ around this cycle preserves all row and column sums and stays within $[\lfloor R_{ij} \rfloor, \lceil R_{ij} \rceil]$ until at least one cycle entry hits an integer. Repeating strictly decreases the number of non-integral entries and terminates in at most $IJ$ steps. $\square$

For any time $t \in [0, 1]$, round each $t P_\ell$ ($1 \le \ell \le K-1$) independently via Lemma 1 to a zero-line-sum integer matrix $Q_\ell$, and set $Q_0 = Q_K = 0$. Reconstruct the three-way integer table $Z$ by

$$Z_k := X_k + Q_k - Q_{k-1} \qquad (k = 1, \dots, K).$$

All three two-way margins of $Z$ agree with those of $X$ and $Y$. Crucially, for **any contiguous interval of layers** $a \le b$ ($1 \le a \le b \le K$), interior rounding terms telescope:

$$\sum_{k=a}^b Z_k \;=\; X_{[a,b]} + Q_b - Q_{a-1} \;=\; \sum_{k=a}^b \bigl((1 - t) X_k + t Y_k\bigr) + (Q_b - t P_b) - (Q_{a-1} - t P_{a-1}).$$

Since $X_k, Y_k \ge 0$ and $t \in [0, 1]$, the convex combination $\sum_{k=a}^b ((1-t) X_k + t Y_k)$ is cellwise $\ge 0$, while $|Q_b - t P_b|_\infty < 1$ and $|Q_{a-1} - t P_{a-1}|_\infty < 1$. Hence every cell of $\sum_{k=a}^b Z_k$ is an integer strictly greater than $-2$, and therefore **$\ge -1$**. Specializing to $b = a$ and $b = a + 1$ gives simultaneously:

$$Z_k \ge -1 \quad (1 \le k \le K) \qquad \text{and} \qquad Z_k + Z_{k+1} \ge -1 \quad (1 \le k \le K-1).$$

---

### 2. Connecting Rounded States Across Threshold Times

Collect all rational times $t \in [0, 1]$ at which some nonzero entry of $t P_\ell$ takes an integer value, together with $0$ and $1$, and sort them as $0 = t_0 < t_1 < \dots < t_M = 1$. Choose a valid zero-sum rounding $Q^{(s)} = (Q_0^{(s)}, \dots, Q_K^{(s)})$ at each grid point $t_s$, with $Q^{(0)} = 0$ (recovering $Z = X$) and $Q^{(M)} = P$ (recovering $Z = Y$).

Consider an interval $(t_s, t_{s+1})$ and its midpoint $t^* := \frac{1}{2}(t_s + t_{s+1})$. Because no entry of $t P_\ell$ crosses an integer on $(t_s, t_{s+1})$, any entry that is non-integral at $t_s$ or $t_{s+1}$ has the same open floor/ceiling interval $(\lfloor t^* P_{\ell,ij} \rfloor, \lceil t^* P_{\ell,ij} \rceil)$ throughout $(t_s, t_{s+1})$, and any entry equal to an integer $m$ at $t_s$ (or $t_{s+1}$) satisfies $|m - t^* P_{\ell,ij}| < 1$. Thus **both $Q^{(s)}$ and $Q^{(s+1)}$ are valid roundings of $t^* P$ at the common midpoint $t^*$**.

Fix $t^*$ and replace the internal boundaries $Q_\ell^{(s)} \to Q_\ell^{(s+1)}$ one index $\ell \in \{1, \dots, K-1\}$ at a time:
- Any hybrid state mixing $Q^{(s+1)}$ on $\{1, \dots, \ell-1\}$ and $Q^{(s)}$ on $\{\ell, \dots, K-1\}$ remains a valid rounding at $t^*$.
- For a fixed $\ell$, the difference $\Delta := Q_\ell^{(s+1)} - Q_\ell^{(s)}$ is an integer matrix with zero row and column sums and entries in $\{-1, 0, +1\}$ (since both lie in $[\lfloor t^* P_\ell \rfloor, \lceil t^* P_\ell \rceil]$). Directing positive entries from rows to columns and negative entries from columns to rows produces an Eulerian balanced directed bipartite graph, which decomposes into edge-disjoint directed simple alternating cycles $C^{(1)}, \dots, C^{(r)}$.
- Applying these cycles one by one updates $Q_\ell$ monotonically toward $Q_\ell^{(s+1)}$ on each cell, so **after every full cycle update**, the entire state $Q$ remains a valid rounding at $t^*$ and therefore satisfies $Z_k \ge -1$ and $Z_k + Z_{k+1} \ge -1$ by Section 1.

Updating $Q_\ell$ by a single alternating cycle $C$ adds $C$ to layer $Z_\ell$ and subtracts $C$ from layer $Z_{\ell+1}$, leaving all other layers untouched.

---

### 3. Splitting Long Cycles via Safe Chords

**Lemma 2 (Two-layer cycle decomposition).** *Let $A, B \in \mathbb{Z}^{I \times J}$ satisfy $A \ge -1$, $B \ge -1$, and $A + B \ge -1$ cellwise, and let $C \in \{-1, 0, +1\}^{I \times J}$ be a simple alternating bipartite cycle of even length $2m \ge 4$ such that $A + C \ge -1$ and $B - C \ge -1$. Then the update $(A, B) \mapsto (A + C, B - C)$ decomposes into $m - 1$ basic $2 \times 2 \times 2$ moves between those two layers such that both layers remain $\ge -1$ after every single move.*

*Proof.* By induction on $m \ge 2$.
- **Base case ($m = 2$):** A $4$-cycle is a single $2 \times 2$ alternating update, so applying $+C$ to $A$ and $-C$ to $B$ is already a single $2 \times 2 \times 2$ basic move.
- **Inductive step ($m \ge 3$):** Pick a row vertex $i_0$ and a column vertex $j_0$ on $C$ at graph distance $3$ along $C$; the pair $e = (i_0, j_0)$ is a chord not belonging to $C$ (since $C$ is simple of length $\ge 6$, and no structural zeros forbid $e$). Splitting $C$ along $e$ yields two shorter simple alternating cycles $C_1, C_2$ (of lengths $4$ and $2m - 2$) that inherit the signs of $C$ on $C$'s edges and take opposite signs $\pm 1$ on the chord $e$, so $C = C_1 + C_2$.

Look at the two integers $A_e, B_e$ at the chord cell $e$. Because $A_e + B_e \ge -1$ and $A_e, B_e \in \mathbb{Z}$, it is impossible for both $A_e \le -1$ and $B_e \le -1$; hence **at least one of $A_e \ge 0$ or $B_e \ge 0$ holds**:
- If the cycle $C_1$ has $(C_1)_e = -1$ (so applying $C_1$ decrements $A_e$ by $1$ and increments $B_e$ by $1$) and $A_e \ge 0$, execute $C_1$ **first**, then $C_2$. After $C_1$, the chord has $(A_e - 1, B_e + 1) \ge (-1, 0) \ge (-1, -1)$.
- Otherwise $(C_1)_e = -1$ with $A_e = -1$, which forces $B_e \ge 0$; then $(C_2)_e = +1$ decrements $B_e$ and increments $A_e$, so execute $C_2$ **first**, then $C_1$. After $C_2$, the chord has $(A_e + 1, B_e - 1) \ge (0, -1) \ge (-1, -1)$ (symmetrically if $(C_1)_e = +1$).

At every non-chord cell, the intermediate table after the first sub-cycle equals either the initial value $(A, B)$ or the final value $(A + C, B - C)$, both of which are $\ge -1$. Moreover, $A + B$ is invariant under every cycle and basic move, so the intermediate pair still satisfies cellwise sum $\ge -1$. Thus both sub-cycles satisfy all hypotheses of Lemma 2 with strictly smaller lengths, completing the induction. $\square$

Concatenating the basic-move sequences of Lemma 2 across all cycles, internal boundaries, and time intervals yields a finite $-1$-safe path of $2 \times 2 \times 2$ basic moves from $X$ to $Y$. $\blacksquare$

---

### 4. Optimality of $-1$ and Failure of Single-Midpoint Decomposition

1. **Sharpness of the lower bound $-1$:** In $2 \times 3 \times 3$, let layer 1 of $X$ be the permutation matrix of $(1,2), (2,3), (3,1)$, let layer 1 of $Y$ be its transpose, and let layer 2 complement layer 1 with respect to $U_{ij} = 1 - \delta_{ij}$. All two-way margins equal $1$ (except $0$ on the diagonal of $U$). No $2 \times 2 \times 2$ basic move is applicable without creating $-1$ on the diagonal, so $X$ is completely isolated in the nonnegative fiber graph; relaxation to $-1$ is strictly necessary.
2. **Non-existence of a single common midpoint:** In [`../audit/example.json`](../audit/example.json) ($5 \times 5 \times 5$, all two-way margins equal to $2$), no single integer table $Z \ge -1$ simultaneously satisfies cellwise layer-transfer distance $\le 1$ to both $X$ and $Y$ (an odd $9$-cycle obstruction prevents balanced $\pm 1$ bipartition; see [`../notes/2026-12-09-no-common-midpoint.md`](../notes/2026-12-09-no-common-midpoint.md)). Multi-step time discretization as in Section 2 connects $X$ and $Y$ in $30$ basic moves (and a shortest known path uses $19$ moves).
3. **Role of no structural zeros:** Lemma 2 relies on placing chords $(i_0, j_0)$ outside the support of $C$. If structural zeros force certain cells to remain $0$ even at intermediate steps, chord moves touching forbidden cells are disallowed and connectivity can fail on both lattice and degree grounds.

---

## 日本語

### 主定理

**定理1.** *任意の自然数 $I, J, K \in \mathbb{N}$ と、三種類の二次周辺和がすべて等しい任意の非負整数表 $X, Y \in \mathbb{Z}_{\ge 0}^{I \times J \times K}$ をとる：*

$$\forall j, k,\ \sum_{i=1}^I X_{ijk} = \sum_{i=1}^I Y_{ijk}; \qquad \forall i, k,\ \sum_{j=1}^J X_{ijk} = \sum_{j=1}^J Y_{ijk}; \qquad \forall i, j,\ \sum_{k=1}^K X_{ijk} = \sum_{k=1}^K Y_{ijk}.$$

*このとき、すべての途中表 $Z$ の全セルを $Z_{ijk} \ge -1$ に保ちながら、$2 \times 2 \times 2$ 基本移動の有限列だけで $X$ から $Y$ へ到達できる。*

ここで **$2 \times 2 \times 2$ 基本移動** $(i, i'; j, j'; k, k')$ とは、各軸から相異なる2添字 $i \neq i'$, $j \neq j'$, $k \neq k'$ を選び、対応する8セルに交互符号 $(\mathbf{1}_{r=i} - \mathbf{1}_{r=i'})(\mathbf{1}_{c=j} - \mathbf{1}_{c=j'})(\mathbf{1}_{l=k} - \mathbf{1}_{l=k'})$ を加える操作である。定理1で $I, J, K > 3$ とすれば、Yoshida–Barnhill (2024; `arXiv:2205.07167`) の **予想14（Conjecture 14）** が肯定的に従う。

$\min(I, J, K) \le 1$ のときは二次周辺和の一致から直ちに $X = Y$ となり、0手の空列で成立する。

---

### 1. 層の累積差のゼロ周辺和丸め

層 $k \in \{1, \dots, K\}$ のスライスを $X_k, Y_k \in \mathbb{Z}_{\ge 0}^{I \times J}$ と書き、差 $D_k := Y_k - X_k$ とその累積和

$$P_\ell := \sum_{k=1}^\ell D_k \qquad (\ell = 0, 1, \dots, K)$$

を定める。二次周辺和の一致により各 $D_k$（したがって各 $P_\ell$）は行和・列和がすべて $0$ の整数行列であり、$P_0 = P_K = 0$ を満たす。

**補題1（ゼロ周辺和の行列丸め）.** *行和・列和がすべて整数（ここでは $0$）である任意の実数行列 $R \in \mathbb{R}^{I \times J}$ に対し、行和・列和を変えず、全成分で $\lfloor R_{ij} \rfloor \le Q_{ij} \le \lceil R_{ij} \rceil$（特に $|Q_{ij} - R_{ij}| < 1$）を満たす整数行列 $Q \in \mathbb{Z}^{I \times J}$ が存在する。*

*証明.* 行頂点と列頂点のあいだに非整数成分 $R_{ij} \notin \mathbb{Z}$ のみを辺として張った二部グラフを考える。各行・各列の和が整数なので、次数 $1$ の頂点は存在しない。非整数成分が残っている限り偶単純閉路が存在するため、閉路に沿って交互に $\pm \varepsilon$ を加減し、いずれかの辺が最初に整数に到達するまで動かせる。行和・列和と $[\lfloor R_{ij} \rfloor, \lceil R_{ij} \rceil]$ を保ったまま非整数成分の個数が真に減るため、高々 $IJ$ 回で終了する。 $\square$

時刻 $t \in [0, 1]$ に対し、各 $t P_\ell$（$1 \le \ell \le K-1$）を補題1により行和・列和ゼロの整数行列 $Q_\ell$ に丸め、$Q_0 = Q_K = 0$ とおく。復元表 $Z$ を

$$Z_k := X_k + Q_k - Q_{k-1} \qquad (k = 1, \dots, K)$$

で定めると、$Z$ の三種類の二次周辺和は $X, Y$ と一致する。さらに任意の連続層区間 $1 \le a \le b \le K$ の和をとると、内部の丸め誤差が相殺（テレスコープ）されて両端だけが残る：

$$\sum_{k=a}^b Z_k \;=\; \sum_{k=a}^b \bigl((1 - t) X_k + t Y_k\bigr) + (Q_b - t P_b) - (Q_{a-1} - t P_{a-1}).$$

右辺第1項は非負端点の凸結合なので $0$ 以上であり、残り2項の誤差はそれぞれ絶対値が厳密に $1$ 未満である。したがって左辺の各セルは $-2$ より真に大きい整数となり、**全セルで $\sum_{k=a}^b Z_k \ge -1$** が従う。特に $b = a$ と $b = a + 1$ から、

$$Z_k \ge -1 \quad (1 \le k \le K) \qquad \text{および} \qquad Z_k + Z_{k+1} \ge -1 \quad (1 \le k \le K-1)$$

が同時に成り立つ。

---

### 2. 閾値時刻の分割と中点での閉路遷移

非零の $P_{\ell,ij}$ について $t P_{\ell,ij}$ が整数値をとるすべての有理時刻と $0, 1$ を集め、$0 = t_0 < t_1 < \dots < t_M = 1$ と並べる。各分点 $t_s$ で丸め状態 $Q^{(s)}$ を一つ固定する（ただし $Q^{(0)} = 0$, $Q^{(M)} = P$ とすると、それぞれ $Z = X$, $Z = Y$ を復元する）。

隣接分点間の中点 $t^* := \frac{1}{2}(t_s + t_{s+1})$ をとると、開区間 $(t_s, t_{s+1})$ 内で整数を横切る成分は存在しないため、**両端の状態 $Q^{(s)}$ と $Q^{(s+1)}$ はいずれも共通の中点時刻 $t^*$ における正当な丸め条件を満たす**。

$t^*$ を固定したまま、内部境界 $\ell = 1, \dots, K-1$ を順に $Q_\ell^{(s)}$ から $Q_\ell^{(s+1)}$ へ置き換える：
- 境界 $\ell - 1$ までを $Q^{(s+1)}$、境界 $\ell$ 以降を $Q^{(s)}$ とした混合状態もすべて $t^*$ の丸め条件を満たす。
- 1つの境界での差 $\Delta := Q_\ell^{(s+1)} - Q_\ell^{(s)}$ は成分が $\{-1, 0, +1\}$ に属する行和・列和ゼロの整数行列なので、正成分を行→列、負成分を列→行に向き付けたオイラー二部グラフは辺素な有向単純閉路 $C^{(1)}, \dots, C^{(r)}$ に分解できる。
- これらを1周ずつ適用すると、各成分は $Q_\ell^{(s)}$ から $Q_\ell^{(s+1)}$ へ単調に移るため、**各閉路の完了時点ごとに状態全体が $t^*$ の丸め箱内に残り**、第1節より単層 $Z_k \ge -1$ と隣接二層和 $Z_k + Z_{k+1} \ge -1$ が保たれる。

境界 $Q_\ell$ への閉路 $C$ の加算は、層 $Z_\ell$ に $+C$、層 $Z_{\ell+1}$ に $-C$ を加える二層更新である。

---

### 3. 隣接二層和を用いた長い閉路の弦分割

**補題2（二層間の閉路分解）.** *整数行列 $A, B \in \mathbb{Z}^{I \times J}$ が成分ごとに $A \ge -1$, $B \ge -1$, $A + B \ge -1$ を満たし、長さ $2m \ge 4$ の単純交互閉路 $C \in \{-1, 0, +1\}^{I \times J}$ の更新後も $A + C \ge -1$, $B - C \ge -1$ を満たすとする。このとき $(A, B) \mapsto (A + C, B - C)$ は、一手ごとに両層の全セルを $-1$ 以上に保つ $m - 1$ 回の $2 \times 2 \times 2$ 基本移動に分解できる。*

*証明.* $m \ge 2$ に関する帰納法による。
- **$m = 2$（4辺閉路）:** そのまま1手の $2 \times 2 \times 2$ 基本移動である。
- **$m \ge 3$（6辺以上）:** 閉路 $C$ 上で距離 $3$ にある行頂点 $i_0$ と列頂点 $j_0$ を選ぶと、$e = (i_0, j_0)$ は $C$ に含まれない弦となる。弦 $e$ で $C$ を割ると、元の辺で $C$ の符号を引き継ぎ弦 $e$ で互いに逆符号 $\pm 1$ をもつ2つの短い単純交互閉路 $C_1, C_2$（長さ $4$ と $2m - 2$、$C = C_1 + C_2$）に分かれる。

弦 $e$ における二層の整数値 $A_e, B_e$ は $A_e + B_e \ge -1$ を満たすため、両方同時に $-1$ 以下にはなり得ず、**少なくとも一方は $0$ 以上**である。したがって、$A_e \ge 0$ なら $A_e$ から $1$ を引く側の短い閉路を、そうでなければ（$B_e \ge 0$ なので）$B_e$ から $1$ を引く側の短い閉路を **先に** 実行すれば、最初の短い閉路を終えた時点で弦の二層値は $(-1, 0)$ 以上に保たれる。弦以外の全セルは始点値または終点値のいずれかなので $-1$ 以上であり、二層和 $A + B$ はどの閉路・基本移動でも不変である。よって前半・後半の双方に長さの短い帰納法の仮定を適用できる。 $\square$

全分点区間・全内部境界・全閉路にわたって補題2の基本移動列を連結すれば、$X$ から $Y$ への有限かつ全途中表が $-1$ 以上の基本移動列が得られる。 $\blacksquare$

---

### 4. 緩和幅 $-1$ の最適性と単一中継表の限界

1. **下限 $-1$ の最適性:** $2 \times 3 \times 3$ において、2層和を非対角のみ $1$・対角 $0$ の行列 $U$ とし、第1層に長さ $6$ の巡回置換行列とその転置をおくと、非負のままでは適用できる $2 \times 2 \times 2$ 基本移動が1つも存在せず端点は孤立する。したがって一般連結性には $-1$ までの緩和が必要最小限である。
2. **単一の中継表が存在しない例:** [`../audit/example.json`](../audit/example.json)（$5 \times 5 \times 5$、全二次周辺和 $2$）では、両端点とのセル別層間移動量を同時に $1$ 以下に抑える単一の整数中継表 $Z \ge -1$ が存在しない（長さ9の奇閉路による二部化の障害；[`../notes/2026-12-09-no-common-midpoint.md`](../notes/2026-12-09-no-common-midpoint.md) 参照）。第2節の多段階時刻分割により、30手（既知最短は19手）で $-1$ 緩和経路が構成される。
3. **構造的ゼロがない仮定の役割:** 補題2の弦分割は、閉路の支持外のセル $e = (i_0, j_0)$ で一時的に $\pm 1$ を貸し借りできることを用いている。途中表でも常に $0$ を強制する構造的ゼロがある場合は、弦の基本移動が禁止されるため連結性が崩れ得る。
