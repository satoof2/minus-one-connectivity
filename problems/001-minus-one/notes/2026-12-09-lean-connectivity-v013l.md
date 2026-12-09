# V-013　一般の経路生成の形式証明

[担当 E](2026-12-09-lean-boundary-path-v013e-83af.md)・[D](2026-12-09-lean-prefix-safety-v013j.md)・[F](2026-12-09-lean-grid-states-v013k.md) を [Connectivity.lean](../lean/Connectivity.lean) に統合した。V-013 の形式化は成立。

## 証明の範囲と接続

MinusOne.Connectivity.generate_replay は任意の有限サイズ I,J,K の整数表 x,y、両者の非負性、三種類の二次周辺和の一致のみから、計算可能な generate の移動列について replay x moves = some y を返す。replay_spec により全途中表は Safe。各 Move は各軸の異なる二添字間の交互符号更新で、margins により三周辺和を保存する。各軸が4以上に制限した存在の系は conjecture14。全セルで基本移動が許されるモデルを使う。

一区間では内部境界を番号順に左状態から右状態へ置き換える。混合状態は各境界で左右どちらかの丸めなので同じ中点の箱に入る。E の transition に D の restore_safe と restore_pairSafe を渡して一境界の経路を生成する。端の二境界は左右で一致し、空の移動列でよい。次に F の grid_midpoint で全区間に適用し、grid_start と grid_finish で端点を一致させる。丸めた行列族を格納してから参照する計算と元の関数の外延的一致も証明した。

## 再検証

Lean 4.19.0。lean ディレクトリで lake build。全 .lean、lean-toolchain、lakefile.toml、lake-manifest.json を新規ディレクトリにコピーして同じビルドを行えば、既存の .olean に依存しない。lake env lean --stdin で次を確認する。

```lean
import Connectivity
#print axioms MinusOne.BoundaryPath.transition_replay
#print axioms MinusOne.Connectivity.generate_replay
#print axioms MinusOne.Connectivity.conjecture14
```

各結果は propext, Classical.choice, Quot.sound のみ。最終定理と系に sorryAx や独自公理の依存はない。

有限確認では [独立検査器](../audit/check.py) を使う。lean のビルド後、問題ディレクトリで python3 -B audit/check_lean.py 入力.json を実行する。Lean 側の各軸の順序付き添字対を昇順に並べ、反転回数で符号を調整して Python に渡す。有限例の入力条件の判定に使う native_decide は上記一般定理の依存に入らない。

- 2×2×2 で X は添字和偶数のセルが2、他は0、Y=2−X。2手、全状態の最小値0。
- 3×3×3 で X は k≡i+j (mod 3) の指示表、Y は k≡i+j+1 (mod 3) の指示表。4手、最小値−1。
- 1×2×1 で X=Y=[[[2],[0]]]。0手、最小値0。

第三者による原論文の記述と形式化の照合、文献上の先取性の確認が残る。次は定理の仮定、replay_spec、基本移動の定義を一組として独立レビューに回せる。
