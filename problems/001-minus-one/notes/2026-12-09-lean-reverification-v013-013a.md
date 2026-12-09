# V-013　クリーンビルド再検証と 5×5×5 独立再生の確認

前セッションの統合完了直後（[統合ノート](2026-12-09-lean-connectivity-v013l.md)）に実行中だったキャッシュなし再検証と、`5×5×5` 保存例の Lean 経路再生を引き継いで完了した。

## 証明の確認（クリーンビルドと公理検査）

`.lake` を含まない新規ディレクトリに `lean/*.lean`（全11ファイル）、`lakefile.toml`、`lake-manifest.json`、`lean-toolchain`（`leanprover/lean4:v4.19.0`）のみをコピーし、`lake build` が最初から全て成功することを確認した。

- 全 `.lean` ファイルに `sorry`、`axiom`、`admit`、`unsafe`、`extern`、`implemented_by` は含まれない。
- `lake env lean --stdin` で次の公理依存を確認した。
  - `MinusOne.BoundaryPath.transition_replay` : `[propext, Classical.choice, Quot.sound]`
  - `MinusOne.Connectivity.generate_replay` : `[propext, Classical.choice, Quot.sound]`
  - `MinusOne.Connectivity.conjecture14` : `[propext, Classical.choice, Quot.sound]`
- 定理 `generate_replay` が使う仮定は、任意の自然数サイズ `I, J, K` の整数表 `x, y` に対する非負性 `Nonnegative x`、`Nonnegative y` と、三種類の二次周辺和の一致 `SameMargins x y` のみ。全セルに下限 `−1`（`Safe`）を課し、任意の異なる二添字組3軸からなる `2×2×2` 基本移動（`Move.apply`）を許すモデルで `replay x (generate hx hy hm).val = some y` を結論する。

## 有限範囲の計算（独立検査器による再生）

`Connectivity.lean` の `storeState` / `readState` による分点丸め行列の具体化を含めた状態で、問題ディレクトリから `python3 -B audit/check_lean.py <入力.json>` を実行し、Lean の `#eval` が出力した移動列を Python 側の独立検査器 [check.py](../audit/check.py) で再生した。

- `audit/example.json`（`5×5×5`、共通の符号付き中継表が存在しない反例端点対）: `OK: 30 basic moves, minimum -1`
- `1×2×1`（`X = Y = [[[2], [0]]]`）: `OK: 0 basic moves, minimum 0`
- `2×2×2`（添字和偶奇の二値倍表とその補表）: `OK: 2 basic moves, minimum 0`
- `3×3×3`（`k ≡ i + j` と `k ≡ i + j + 1 (mod 3)` の指示表）: `OK: 4 basic moves, minimum -1`
- Python 側の既存検査スイート `python3 -B audit/exercise.py` および保存済み証明書 `python3 -B audit/check.py audit/example.json audit/example.moves.json`: すべて通過。

## 判明したこと・残った論点・次の手順

- **判明したこと**: D・E・F を統合した `Connectivity.lean` はキャッシュなし環境で再現可能にビルドでき、Lean 側の経路生成器が出す移動列は `5×5×5` の非自明例を含め独立検査器でも下限 `−1`・終点一致を満たす。また、全セルで `−1` まで許すモデルでは V-013 が任意サイズで肯定的に解決されたため、非負端点間の連結性を妨げる反例はこのモデル内には存在しない（V-002 への帰結）。
- **残った論点**:
  1. 形式定義（`MinusOne.lean`・`PrefixModel.lean`・`Connectivity.lean`）と問題文・Yoshida–Barnhill 予想14の定式化との第三者照合、および文献上の先取性確認。
  2. [verification.md](../verification.md) の V-002（「連結性を妨げる条件」、現在「未着手」）を、V-013 成立を受けて「全セル −1 緩和では障害なし（追加制約による障害は `002-structural-zeros`・`003-bounded-tables` で扱う）」と整理するか。
  3. [audit/README.md](../audit/README.md) 末尾の「証明支援系による形式検証は未了」という旧記述の更新と、`check_lean.py` の追記提案（並行セッションのコミット `891fbbd` と競合しないよう共有ファイルは未変更のまま本ノートに記録）。
- **次に試す具体的な手順**:
  1. `MinusOne.lean`・`PrefixModel.lean`・`Connectivity.lean` の仕様部分（`Table`, `Move`, `Safe`, `replay_spec`, `SameMargins`, `conjecture14`）のみを対象に、定義の過不足がないか独立レビューにかける。
  2. V-002 の判定を更新して `001-minus-one` を締め、構造的ゼロ（`problems/002-structural-zeros/`）または上限付き表（`problems/003-bounded-tables/`）での障害探索へ移る。
