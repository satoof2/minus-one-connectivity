# V-013 担当 A　符号付き閉路分解の完全性

[前回の証明書と未解決事項](2026-12-09-signed-cycles-v013a.md)・[並行計画](2026-12-09-lean-parallel-plan-v013e.md)・[Lean 実装](../lean/SignedCycles.lean)

## 判定と統合用の型

A の単独受入条件は成立。任意の自然数 I,J と整数行列 H について、行和・列和がすべてゼロなら decompose H は必ず成功する。零行列の分岐は空列。名前空間 MinusOne.SignedCycles の計算可能な入口は次の型を持つ。

```lean
certifiedDecomposition (H : Cycle.Matrix I J)
  (rows : ∀ i, axisSum J (H i) = 0)
  (cols : ∀ j, axisSum I (fun i => H i j) = 0) : Certificate H
```

cycles の各要素から row, col, rest, rows, cols を取り出し Cycle.generate_replay に渡せる。Certificate.exactSum は境界の総和、prefixes は任意の接頭和の上下限、steps はその時点の残差と各更新の符号の整合性を与える。

## 証明

非零なら正の成分がある。各列に正の成分がなければ、符号反転した列は非負で和がゼロなので全成分がゼロになるためである。正の辺から逆向きに歩くと、行和ゼロから同じ行の負辺があり、列和ゼロからその列の正辺がある。walkSigned はこの経路の符号と行・列の重複なしを帰納法の不変条件にする。既訪問の列を見つけたらその列を含む接頭部を、既訪問の行ならその行の直前までの接頭部を使って閉じる。重複がなければ新規の行を追加する。異なる行の個数は I 以下なので燃料 I+1 で足りる。

signedValues は各訪問行での境界寄与を、正辺の +1 と負辺の −1 に分ける。起点の正辺で境界はちょうど +1。したがって境界を引くとどの成分でも絶対値が増えず、起点では真に減る。signedDecrease は二重和 mass の真の減少を与える。residualMargins により再帰入力も同じ二仮定を満たす。decompose_complete は mass による整礎帰納法で成功を示す。

## 検証と再現

lean ディレクトリで Lean 4.19.0 の lake build と lake env lean SignedCycles.lean を実行。後者は単独モジュールの型検査。さらに一時ディレクトリへ olean を出力し、import SignedCycles を含む別ファイルから呼び出した。decompose_complete と certifiedDecomposition の #print axioms はともに propext, Classical.choice, Quot.sound。

有限実行例は次の二入力。行列を下記のとおり定義し、両周辺和の証明を by decide として評価できる。

```lean
open MinusOne MinusOne.Cycle MinusOne.SignedCycles
private def h : Matrix 3 4 := fun i j =>
  ([[2,-1,-1,0],[-1,0,2,-1],[-1,1,-1,1]] : List (List Int))[i.val]![j.val]!
#eval (certifiedDecomposition h (by decide) (by decide)).cycles.map
  (fun c => (c.row,c.col,c.rest))
#eval (certifiedDecomposition (fun (_ : Fin 0) (_ : Fin 3) => (0 : Int))
  (by decide) (by decide)).cycles.length
```

結果は順に [(2,1,[(0,0)]), (1,2,[(0,0)]), (2,3,[(1,2)])] と 0。次の統合手順は、隣接する丸め状態の差を H として上の入口を呼び、prefixes を中点の丸め箱の保存に適用すること。V-013 全体の Lean 定理はこの単独受入の対象外。
