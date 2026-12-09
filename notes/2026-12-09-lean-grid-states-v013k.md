# V-013　担当 F 分点状態

[統合計画](2026-12-09-lean-integration-handoffs-v013i.md)の F は受入条件を満たした。[GridStates.lean](../lean/GridStates.lean) は全境界・全セルから累積差成分を列挙し、その所属を証明する。gridState は全分点に B の丸めを割り当てる計算可能な関数。SameMargins から cumulative_balanced と grid_boundaries、各境界の平衡性から grid_balanced と grid_box を得る。grid_start と grid_finish は端点表への復元を証明する。grid_midpoint は C を適用し隣接両状態の共通中点 InBox を一対で返す。K=1 や全差ゼロも量化に含む。

Lean 4.19.0 の既定 lake build は成功。import GridStates に続き名前空間 MinusOne.Prefix の cumulative_balanced, grid_midpoint, grid_boundaries, grid_start, grid_finish に #print axioms を実行し、sorryAx への依存なし。

有限の再現例は lean ディレクトリで lake env lean --stdin に下記を渡す。格子サイズ2、セル(0,0,0)の復元値列 [2,1,0]、同一端点の格子サイズ1を得た。

```lean
import GridStates
open MinusOne MinusOne.Prefix
private def X : Table 2 2 2 := fun i j k => if (i.val+j.val+k.val)%2=0 then 2 else 0
private def Y : Table 2 2 2 := fun i j k => 2-X i j k
private def P := cumulative X Y
#eval gridSize P
#eval List.ofFn (fun s : Fin (gridSize P+1) => restore X (gridState P s) 0 0 0)
#eval gridSize (cumulative X X)
```

次は各 h に grid_midpoint を適用し、E の一境界経路と D の下限を使って内部境界を順次置換する。両端境界は grid_boundaries で一致する。全分点区間を連結し grid_start と grid_finish で最終定理を閉じる部分は未了。
