# V-013　担当 B 統合時の再検証

[並行計画](2026-12-09-lean-parallel-plan-v013e.md)の B は受入完了。[実装](../lean/MatrixRounding.lean)の roundMatrix_spec は I,J が任意、d>0、P の全行和・全列和ゼロだけを仮定する。任意の整数 n で、計算結果の全行和・全列和ゼロと成分別の厳密な丸め誤差、床・天井の範囲を保証する。

Lean 4.19.0 の既定ビルドに MatrixRounding を登録し lake build 成功。外部入力からの #print axioms で roundMatrix_spec と certifiedRound の依存は propext, Classical.choice, Quot.sound のみ。[担当ノート](2026-12-09-lean-matrix-rounding-v013b-83af.md)の有限確認用コードを lake env lean --stdin で再実行。3×4 の正負混合例の周辺和と誤差、d=1、両端時刻、零行列、0×3 の検査は全て true。C の丸め述語との定義的一致を rfl で確認し、二つの丸め結果の差を A に渡す例で二閉路を得た。

A・B・C の単独条件がそろった。次は全累積差の丸めから三次元表を復元し、連続層和の下限を示す PrefixSafety と、一境界ずつ A の接頭和を適用した状態にも同じ下限を適用する一区間の統合定理。一般定理の判定はこの再検証では変更しない。
