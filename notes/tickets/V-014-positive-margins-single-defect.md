# V-014: 正値二次周辺和での単一欠陥（$\delta(Z) \le 1$）連結性と有効サンプル率評価

**進捗。** [正値周辺和の反例](../V014-positive-counterexample.md)を構成した。一様な正値閾値でも単一欠陥連結性は保証できない。以下は当初の評価計画である。

## 1. 背景と実用サンプリング上の目的

$-1$ 緩和空間 $\{Z \ge -1\}$ 全体を一様に歩くと、最大 $\Theta(IJK)$ 個の $-1$ を同時に持つ表が指数関数的に多数存在するため、本来の非負ファイバー $\mathcal{F}_{\ge 0} = \{Z \ge 0\}$ に戻る確率（有効サンプル率）が激減する。

一方、各ステップで負になるセルを高々 1 個（総赤字量 $\delta(Z) := \sum_{i,j,k} \max(0, -Z(i,j,k)) \le 1$）に制限した状態空間 $\mathcal{F}_{-1, \le 1}$ 上で $2 \times 2 \times 2$ 基本移動が連結であれば、チューニングパラメータなしに状態空間の膨張を高々多項式倍に抑えた Jacobson–Matthews 型の実用的厳密サンプラーが直ちに得られる。

[同時 $-1$ 個数障害ノート](../2026-12-10-total-deficit-obstruction.md)により、二次周辺和に $0$ が多い疎表では $6 \times 6 \times 6$ で $\delta(Z) \le 1$ が不連結となる一方、全二次周辺和が正（$\ge 1$）の試験例ではすべて $L^1$ 単調ピボットのみで連結になることが確認されている。本チケットでは **$\delta(Z) \le 1$ サンプラーがエルゴード的かつ高効率に動作する条件と有効サンプル率の下界**を定量化する。

## 2. 既存の足がかり

- **単調単一欠陥ピボット補題**（[`../2026-12-10-total-deficit-obstruction.md`](../2026-12-10-total-deficit-obstruction.md) §3）：
  任意の目標 $Y \in \mathcal{F}_{\ge 0}$ と $Z \in \mathcal{F}_{-1, \le 1} \setminus \{Y\}$ に対し、$D := Z - Y < 0$ のセル（$\delta(Z) = 1$ のときは唯一の $-1$ セル）を中心として 3 軸方向で $D > 0$ のセルを選ぶ基本移動が常に存在し、$\delta(Z') \le 1$ かつ $\|Z' - Y\|_1 \le \|Z - Y\|_1$ を保つ。
- **検証済みスクリプト**：[`../verify_total_deficit.py`](../verify_total_deficit.py)（`monotone_jm_c1_search`）。
  - `audit/example.json`（$5 \times 5 \times 5$ 奇閉路障害例、全二次周辺和 $= 2$）：22 手で連結。
  - $3 \times 3 \times 3$ の台が素な $\{-1,0,1\}$ 移動全 402 組：すべて連結。
  - $6 \times 6 \times 6$ トーラス反例に巡回ラテン方格を加えて全二次周辺和 $\ge 1$ とした表：17 手で連結。
  - ラテン方格（全二次周辺和 $= 1$ の $n \times n \times n$ 表）：Jacobson & Matthews (1996) により任意の $n$ で連結。

## 3. 具体的な検討・評価課題

1. **正値二次周辺和での $\delta(Z) \le 1$ 連結性の決着**
   - すべての二次周辺和が $1$ 以上（$\sum_k X(i,j,k) \ge 1,\ \sum_j X(i,j,k) \ge 1,\ \sum_i X(i,j,k) \ge 1$）である任意の $I \times J \times K$ ファイバーにおいて、$\mathcal{F}_{-1, \le 1}$ が $2 \times 2 \times 2$ 基本移動で連結であることを証明するか、または最小の反例を構成する。
   - 特に単調ピボット列で $\|Z' - Y\|_1 = \|Z - Y\|_1$ の等号プラトーが閉路を作り得るかを解析し、正値周辺和がプラトー脱出（厳密減少ステップの存在）を保証するか判定する。
   - 仮に閾値 $1$ で反例がある場合は、一様な定数閾値 $M \ge m_0$（または全セル正の表を含むファイバー条件、Yoshida–Barnhill Theorem 7 型条件）で $\delta(Z) \le 1$ が成立する最小閾値 $m_0$ を決定する。

2. **サンプリング・ゼロ混在表に対する事前エルゴード判定条件**
   - 実データでは一部の二次周辺和のみ $0$ である場合が多い。与えられた二次周辺和 $(M_{IJ}, M_{IK}, M_{JK})$ だけから（マルコフ基底を計算せずに）$\mathcal{F}_{-1, \le 1}$ が連結であることを保証する多項式時間チェック可能な十分条件（例：非零周辺和が張る三部グラフの短閉路性・頂点次数条件）を導出する。

3. **有効サンプル率（非負ファイバー訪問確率）の下界評価**
   - $\mathcal{F}_{-1, \le 1}$ 上の一様定常分布（Metropolis–Hastings 連鎖）において、本来の非負表が得られる割合
     $$\rho_1 := \frac{|\mathcal{F}_{\ge 0}|}{|\mathcal{F}_{\ge 0}| + |\mathcal{F}_{-1, =1}|}$$
     の下界を $I, J, K$（および周辺和）の関数として評価する。
   - **目標評価アプローチ**：各不適正表 $Z \in \mathcal{F}_{-1, =1}$ から適正表 $\mathcal{F}_{\ge 0}$ へ有限ステップ（または二部マッチング／多対一写像）で戻す単射に近い対応を構成し、$|\mathcal{F}_{-1, =1}| / |\mathcal{F}_{\ge 0}| \le \mathrm{poly}(I, J, K)$ を証明する（ラテン方格における improper/proper 比の評価の一般化）。

## 4. 完了条件（Deliverables）

- 正値二次周辺和における $\delta(Z) \le 1$ 連結性の証明（または反例と修正閾値 $m_0$ の証明）を記録したノート・論文命題。
- $|\mathcal{F}_{-1, =1}| / |\mathcal{F}_{\ge 0}|$ の明示的な多項式上界（有効サンプル率 $\rho_1 \ge 1 / \mathrm{poly}(I, J, K)$ の保証）。
- 小〜中規模のランダム正値周辺和・準正値周辺和ファイバーでの網羅検証スクリプト（必要に応じて Lean 4 での `Safe1` 仕様への拡張）。

## 5. 参考文献・関連プレプリント（要監査 AI 論文を含む）

- **Jacobson, M. T. & Matthews, P. (1996)**, *Generating uniformly distributed random Latin squares*, J. Combin. Designs 4(6):405–437. — 全二次周辺和 $= 1$ における $\delta(Z) \le 1$ 連結性と proper/improper 状態空間比評価の原典。
- **Prokof'ev, N. & Svistunov, B. (2001)**, *Worm algorithms for classical statistical models*, Phys. Rev. Lett. 87:160601. — 正の粒子密度（流動性）がある格子系における単一欠陥（ワーム）拡散アルゴリズムの物理的対応物。
- **De Loera, J. A. & Onn, S. (2006)**, *Markov bases of three-way tables are arbitrary*, J. Symbolic Comput. 41(2):173–181; **Kahle, T., Rauh, J. & Sullivant, S. (2014)**, *Positive margins and primary decomposition*, J. Commut. Alg. 6(2):173–208. — 二次周辺和のゼロ配置（主退化面への張り付き）がマルコフ基底とトーリックイデアル複雑性を爆発させる機構。
- **[要監査 AI プレプリント] OpenAI `openai/math` (2026-10)**, *Polynomial Mixing of the Switch Chain for Every Graphical Degree Sequence*. — 2 次元対称グラフの $2\times 2$ 交換連鎖において、Curveball 型射影と **3 行（スライス）分散不等式**で局所再サンプリング評価を大域スペクトルギャップに持ち上げる手法を提案。正値周辺和での単一欠陥連鎖のプラトー脱出・混合評価の参考候補（仮定と証明ギャップの事前監査が必要）。
- **[要監査 AI プレプリント] OpenAI `openai/math` Family 162 (2026-10)**, *Counterexamples to Ryser's covering and Gyárfás's tree-cover conjectures*. — 三部・多部一様ハイパーグラフ（三元二値表・部分ラテン方格と同型）の極値構成法。準正値周辺和（一部に $0$ が混じる境界領域）で $\delta(Z) \le 1$ を破る最小反例探索の参考。
