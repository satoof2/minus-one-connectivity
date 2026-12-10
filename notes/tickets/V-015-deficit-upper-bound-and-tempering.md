# V-015: 疎表における同時赤字数上界の改善と焼きなまし重み $\lambda$ の設計基準

## 1. 背景と実用サンプリング上の目的

正確条件付き検定が最も必要とされる疎な分割表（標本数 $N$ に対してセル数 $IJK$ が大きく、サンプリング・ゼロ $M = 0$ が多数現れる実データ）では、[V-014](V-014-positive-margins-single-defect.md) の単一欠陥制限や任意の定数打ち切り $\delta(Z) \le c$ では状態空間が分断される（[`../2026-12-10-total-deficit-obstruction.md`](../2026-12-10-total-deficit-obstruction.md) 定理 2）。

このため一般の疎表向け MCMC サンプラーでは、総赤字量 $\delta(Z) = \sum_{i,j,k} \max(0, -Z(i,j,k))$ に対して
- **ハード打ち切り上限** $\delta(Z) \le C$、および
- **指数ペナルティ重み（焼きなまし）** $\pi_\lambda(Z) \propto \lambda^{\delta(Z)}$（$0 < \lambda < 1$、または Simulated / Parallel Tempering）

を導入する必要がある。しかし実用上、
1. 打ち切り閾値 $C$ をエルゴード性を壊さない最小必要値 $c^*$ より小さく取ると**サンプラーが分断されて誤った $p$ 値を出し**、逆に現行証明の粗い上界 $C \approx \frac{1}{2}IJK$ まで広げると状態空間が無駄に膨張する。
2. ペナルティ率 $\lambda$ を小さくすると遷移障壁 $\lambda^{c^*}$ の通過に指数時間がかかり、$\lambda \to 1$ にすると非負表 $\mathcal{F}_{\ge 0}$ の定常確率 $\pi_\lambda(\mathcal{F}_{\ge 0})$ が崩壊する。

起票時点で、$n \times n \times n$ 表の最悪必要赤字数 $c^*(n)$ は **下界 $\Omega(n)$ と現行証明の上界 $< \frac{1}{2}n^3$** の間に大きなギャップがある。本チケットではこの上界を劇的に引き下げ、観測された周辺和から安全な打ち切り上限 $C_{\mathrm{safe}}$ と最適ペナルティ $\lambda$ を決める実用的評価式を与える。

## 2. 既存の足がかり

- **現行構成の上界**：[`../../paper/main.tex`](../../paper/main.tex) の累積差丸め経路では、端の 2 層（$k=1, K$）が中継点で非負かつ隣接 2 層和 $\ge -1$ であることから
  $$\delta(Z) \;\le\; \min\bigl(IJ - \max(I, J),\ S\bigr)\Bigl\lfloor \frac{K - 1}{2} \Bigr\rfloor + \min(I, J) - 1 \;<\; \frac{1}{2} I J K$$
  （$S \le \min(IJ, N)$ は正の串刺し和を持つ平面位置 $(i, j)$ の個数、$N$ は総標本数）。
- **既知の下界**：$m \times m$ 平坦トーラス表（$n = m^2/3$）で $\delta(Z) \ge \lceil 2\sqrt{n/3}/3 \rceil = \Omega(\sqrt{n})$、双曲 $\{3, 8\}$ エクスパンダー被覆表で $\delta(Z) = \Omega(n)$。なお平坦トーラスでの `audit/generate.py` 実測値は $m=6,9,12$（$n=12,27,48$）に対し $\delta = 7, 12, 16$ とすでに $\frac{1}{2}n^3$ より遥かに小さい $O(\sqrt{n})$ に収まっている。

## 3. 具体的な検討・評価課題

1. **波面スイープ（Wave-front）構成による一般上界 $O(IJK) \to O(IJ)$ または $O(I+J+K)$ への改善**
   - 現行証明は全内部境界 $\ell = 1, \dots, K-1$ と全平面位置 $(i, j)$ を時刻 $t$ で同時に分数補間・丸めするため、体積比例の $-1$ が同時に立ち上がる。
   - 層方向または平面領域を局所的な「波面（境界層）」として順にスイープ・解消するアルゴリズムを設計し、任意の非負端点を結ぶのに必要な同時 $-1$ 個数の最悪上界を **面積オーダー $O(\min(IJ, JK, KI))$**（さらには **線形オーダー $O(I+J+K)$** が可能か）へ引き下げる。
   - もし $c^*(n) = \omega(n)$（例えば一般化多角形や高次数旗複体による $\Omega(n^{1+\alpha})$ 下界）が存在する場合はそれを構成し、$c^*(n)$ の漸近指数 $\Theta(n^\gamma)$ を確定する。

2. **実データ周辺和から計算可能な「データ依存安全上限 $C_{\mathrm{safe}}(M)$」の導出**
   - 観測表の総標本数 $N = \sum_{i,j,k} X(i,j,k)$ や非零周辺和の個数・グラフ木幅／種数を使って計算できる、現場の疎表で $IJK$ より桁違いに小さいエルゴード保証付き打ち切り値 $C_{\mathrm{safe}}(M)$ を導出する（例：$N$ が小さい疎表での $C_{\mathrm{safe}} \le \alpha N$ 型の厳密評価）。

3. **焼きなまし重み $\pi_\lambda(Z) \propto \lambda^{\delta(Z)}$ のトレードオフ解析と温度設計則**
   - 重み $\pi_\lambda(Z) \propto \lambda^{\delta(Z)}$ の下で、
     1. 非負ファイバー訪問確率 $\pi_\lambda(\mathcal{F}_{\ge 0}) = \bigl(1 + \sum_{r=1}^{C} \frac{|\mathcal{F}_{-1,=r}|}{|\mathcal{F}_{\ge 0}|} \lambda^r\bigr)^{-1}$ が定数以上（例：$\ge 1/4$）に保たれる臨界ペナルティ $\lambda_{\mathrm{crit}}$ の下界（例：$\lambda \le O(1 / \mathrm{poly}(I,J,K))$ または局所分岐数からの評価）を与える。
     2. $c^* \ge 2$ の障壁がある疎表において、単一温度 $\lambda$ と **Simulated Tempering / Wang–Landau 型適応重み $w_r \approx |\mathcal{F}_{\ge 0}| / |\mathcal{F}_{-1,=r}|$**（各赤字レベル $r = 0, 1, \dots, C_{\mathrm{safe}}$ にほぼ均等に滞在させる重み）の優劣を理論・数値の両面で評価する。

## 4. 完了条件（Deliverables）

- 改善された同時赤字数上界定理（およびデータ依存上限公式 $C_{\mathrm{safe}}(M)$）の証明と、対応する小赤字経路生成器プロトタイプ。
- $c^*(n)$ の上下界ギャップについての理論決着（または改善された上下界表）。
- $\lambda^{\delta(Z)}$ 重み vs レベル別適応重み（Simulated Tempering）における有効サンプル率・障壁通過時間の定量設計指針ドキュメント。

## 5. 参考文献・関連プレプリント（要監査 AI 論文を含む）

- **Jerrum, M., Sinclair, A. & Vigoda, E. (2004)**, *A polynomial-time approximation algorithm for the permanent of a matrix with non-negative entries*, J. ACM 51(4):671–697. — 欠陥状態の重みを適応的に制御して非負（完全マッチング）状態への訪問率と遷移障壁のバランスを取る古典的規範。
- **Wang, F. & Landau, D. P. (2001)**, *Efficient, multiple-range random walk algorithm to calculate the density of states*, Phys. Rev. Lett. 86(10):2050–2053; **Marinari, E. & Parisi, G. (1992)**, *Simulated tempering: a new Monte Carlo scheme*, Europhys. Lett. 19(6):451–458. — 核生成障壁（$|\partial \Omega| \le 6\,\delta(Z)$）を跨ぐための赤字レベル別平坦化ヒストグラム重み設計。
- **[要監査 AI プレプリント] OpenAI `openai/math` (2026-10)**, *A Fully Polynomial Randomized Approximation Scheme for Perfect Matchings in General Graphs*（および人間研究者による簡略化検証プレプリント **Liu & Meng, Oct 2026**, *A simplified proof of the FPRAS for counting perfect matchings*）. — 二部グラフでは定数個の欠陥（ワーム）で回せる一方、一般グラフでは奇閉路による退化障壁で定数欠陥連鎖が詰まる問題を、2 状態間の **Restricted Poincaré Inequality** と重み管理で突破したと主張。疎三元表で定数赤字が詰まる構造と完全に並行しており、課題 3 の重み付き遷移解析の最重要参照先（Lean 4 同梱だが定義監査要）。
- **[要監査 AI プレプリント] OpenAI `openai/math` Family 118 (2026-10)**, *Unbounded bin-packing gaps and the modified integer round-up conjecture*. — LP 緩和と整数解の丸めギャップが定数で抑えられず非有界に開く構成。セル単位の丸め下限が $\ge -1$ に保たれながら同時赤字総量 $\delta(Z)$ が非有界化する現象の整数計画法側の対応物。

## 6. 進捗

[カクタス射影での上限と温度比較](../2026-12-10-cactus-deficit.md) に、周辺和から判定できる上限 0 または 1 と証明、訪問率の十分条件、障壁 2 の証明書経路上での到達時間・ESS の厳密比較を記録した。[経路生成器](../../audit/cactus.py) は IJ 射影に対応する。一般の疎表での面積上界と全成分での温度比較は継続課題。

6×6×6 ねじれトーラスでは赤字上限 2 の到達成分全体（1,676 状態）を列挙し、全基本移動の一様提案で訪問率・到達時間・端点符号 ESS を評価した。[全成分の数表と導出](../2026-12-10-cactus-deficit.md#赤字上限-2-でのねじれトーラス到達成分)、[再現スクリプト](../verify_torus_tempering.py)。一般上界と他の疎表への温度設計の拡張は継続課題。

**一般上界を改善。** 任意の非負端点で境界の累積質量を階層的に丸めることにより、立方表の上界を O(n³) から **O(n² log n)** に改善した。周辺和から計算できる漸化式、全基本移動での保証、有限サイズ用の四分の一体積上界を含む。[一般定理と証明](../2026-12-10-general-deficit.md)、[証明書生成器](../../audit/deficit_path.py)、[回帰検証](../../audit/exercise_deficit.py)。面積上界および漸近指数の確定は未解決。
