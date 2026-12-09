# Three-Way Table Moves

二次周辺和を固定した三元分割表について、基本移動による連結性とサンプリングを調べる研究リポジトリです。二次周辺和とは、三つの軸のうち一つに沿って合計して得られる二次元の表です。基本移動では、各軸から二つずつ添字を選び、対応する `2×2×2` ブロックの8セルに交互符号で ±1 を加えます。

## −1 緩和連結性

同じ三種類の二次周辺和を持つ非負整数表の任意の対について、すべての途中表の全セルを −1 以上に保ちながら、基本移動だけで一方から他方へ到達できることを示す構成的証明を収録しています。対象は任意サイズの三元表で、セルごとの追加制約を課さない場合です。この一般定理は Lean 4 で形式検証済みです。原論文の記述との第三者照合と、文献上の先取性の確認は未了です。[一般証明](problems/001-minus-one/notes/2026-12-09-prefix-rounding-proof.md) · [Lean 形式化](problems/001-minus-one/lean/Connectivity.lean) · [検証記録 V-013](problems/001-minus-one/verification.md#v-013-任意サイズで非負端点を-1-緩和で結べるか)

## Lean による形式検証

`problems/001-minus-one/lean/` に Lean 4.19.0 の形式化があります。主定理 `MinusOne.Connectivity.generate_replay` は、任意サイズの非負整数表 `x, y` が三種類の二次周辺和を共有するとき、計算可能な関数 `generate` が返す移動列について `replay x moves = some y` を示します。`replay` は全途中表のセル値が −1 以上であることを各手で検査します。依存する公理は `propext`, `Classical.choice`, `Quot.sound` だけで、`sorry` は含みません。

```sh
cd problems/001-minus-one/lean
lake build
echo 'import Connectivity
#print axioms MinusOne.Connectivity.generate_replay' | lake env lean --stdin
```

ビルド後に `problems/001-minus-one/` で `python3 -B audit/check_lean.py 入力.json` を実行すると、Lean が生成した経路を独立検査器 `check.py` で再生できます。各モジュールの役割と再検証の詳細は[統合記録](problems/001-minus-one/notes/2026-12-09-lean-connectivity-v013l.md)にあります。

## 経路を検査する

リポジトリのルートで次を実行すると、保存済みの `5×5×5` の例について、各手が合法で、途中のセル値が −1 以上に保たれ、指定された終点に到達することを確認できます。Python 3 の標準ライブラリだけで実行できます。

```sh
cd problems/001-minus-one/audit
python3 check.py example.json example.moves.json
```

自分の端点対で経路を生成する方法と、実装を検証した有限範囲は、[検証手順](problems/001-minus-one/audit/README.md)を参照してください。

## 探索中の問題

- [−1 緩和の連結性と障害](problems/001-minus-one/problem.md)
- [構造的ゼロと格子の障害](problems/002-structural-zeros/problem.md)
- [セル上限付きの表と 0–1 表](problems/003-bounded-tables/problem.md)
- [一時的な負値を許すサンプリング](problems/004-sampling/problem.md)

## 研究記録の進め方

問題ごとにディレクトリを作り、問題の定義、探索の記録、未解決の検証事項を管理します。

```text
AGENTS.md
problems/
  _template/
    problem.md       問題文・仮定・現在地
    verification.md  要検証事項・判定・根拠
    notes/           セッションごとの研究ノート
```

## 問題を始める

`problems/_template/` を `problems/001-短い名前/` などにコピーし、`problem.md` に問題文と分かっている仮定を書きます。次のセッションには、問題ディレクトリと調べたい論点を渡します。

依頼例「`problems/001-minus-one/` の V-001 について、小さいケースの反例を探して。調べた範囲と再現方法を研究ノートに残して。」

## セッションをつなぐ

1. `problem.md` で問題と仮定を確認し、`verification.md` で検証する論点を選びます。
2. `notes/` にセッション固有のファイルを作り、導出、実験、行き詰まった方針を記録します。
3. 検証結果や新しい論点を根拠へのリンク付きで `verification.md` に反映します。次の判断に影響する進展があれば `problem.md` の「現在地」も更新します。

複数エージェントには同じ問題ディレクトリを渡し、証明の試行、反例探索、既存の導出の点検など、調べる論点を指定します。並行作業中は各自のノートに書き、共有ファイルへの反映は担当セッションがまとめます。
