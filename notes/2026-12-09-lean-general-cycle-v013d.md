# V-013 任意長の単純偶閉路

[前段の六辺補題](2026-12-09-lean-hexagon-v013c.md)を任意長に拡張した。[Cycle.lean](../lean/Cycle.lean) の generate_replay は、相異なる行列頂点を巡回順で与えた単位交互閉路について、指定二層の和が各位置で−1以上、始点・更新後が安全なら、安全な基本移動列を生成して指定終点に到達すると述べる。層の順序を交換すれば逆向きも扱える。

各訪問行の直前・直後の列に−1,+1、起点行の最初・最後の列に+1,−1を置く境界を独立に定義し、長方形の和との一致を delta_boundary で証明した。generate は弦の第一層の値で実行順序を選び、毎回リストの先頭を一つ除いて再帰する。全体の lake build に成功。generate_replay の #print axioms 出力は propext, Quot.sound のみ。

## 有限の実行確認

4×4×2 の一例。下記を example.lean として lean ディレクトリから lake env lean example.lean で再現。列対は (1,2), (2,3), (0,1) の順で、最初の弦の減算を最後に回した。全セルの終点一致は true。

```lean
import Cycle
open MinusOne MinusOne.Cycle
def layers : Pair 2 := ⟨0,1,by decide⟩
def edges : List (Edge 4 4) := [(1,1),(2,2),(3,3)]
def start : Table 4 4 2 := fun i j k => if i = 0 ∧ j = 1 ∧ k = 0 then -1 else 1
def moves := (generate layers 0 0 edges (by decide) (by decide) start
  (by decide) (by unfold PairSafe; decide) (by decide)).val
#eval moves.map (fun m => (m.col.pos.val,m.col.neg.val))
#eval match replay start moves with
  | none => false
  | some z => decide (∀ i j k, z i j k = shift layers (boundary 0 0 edges) start i j k)
```

## 残る論点

一般端点に対する V-013 の形式検証は継続中。次は行和・列和ゼロの整数行列から符号整合的な単純有向閉路を取り出し、上の巡回列形式へ変換する。累積差の有理丸め、その有限分点間の接続、全経路の合成も残る。
