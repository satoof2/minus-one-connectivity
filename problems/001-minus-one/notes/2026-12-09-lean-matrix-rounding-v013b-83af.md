# V-013 担当 B　行列の有理丸めと周辺和保存の形式検証

[問題定義](../problem.md)・[要検証事項](../verification.md)・[一般証明](2026-12-09-prefix-rounding-proof.md)・[並行検証計画](2026-12-09-lean-parallel-plan-v013e.md)・[統合進捗](2026-12-09-lean-integration-status-v013f.md)・[Lean 実装](../lean/MatrixRounding.lean)

## 判定と統合用の型

`V-013` 並行計画における担当 B（`MatrixRounding.lean`）の単独完了判定はすべて成立。未証明箇所（`sorry` / `sorryAx`）はない。名前空間 `MinusOne.MatrixRounding` に、証明引数を要しない計算可能関数 `roundMatrix` と、統合用の証明書付き入口 `certifiedRound` の双方を用意した。

共通丸め述語 `Rounded` は `TimeGrid.Rounded` と定義的に一致（`rfl`）し、周辺和条件も `SignedCycles.certifiedDecomposition` の引数型とそのまま整合する。

```lean
abbrev Rounded (n d p q : Int) : Prop :=
  -d < d * q - n * p ∧ d * q - n * p < d

abbrev MatrixRounded {I J : Nat} (n d : Int) (P Q : Cycle.Matrix I J) : Prop :=
  ∀ i j, -d < d * Q i j - n * P i j ∧ d * Q i j - n * P i j < d

abbrev RowSumZero {I J : Nat} (M : Cycle.Matrix I J) : Prop :=
  ∀ i : Fin I, axisSum J (fun j => M i j) = 0

abbrev ColSumZero {I J : Nat} (M : Cycle.Matrix I J) : Prop :=
  ∀ j : Fin J, axisSum I (fun i => M i j) = 0

def roundMatrix {I J : Nat} (n d : Int) (P : Cycle.Matrix I J) : Cycle.Matrix I J

theorem roundMatrix_spec {I J : Nat} (n d : Int) (P : Cycle.Matrix I J)
    (hd : 0 < d) (hrow : RowSumZero P) (hcol : ColSumZero P) :
    RowSumZero (roundMatrix n d P) ∧
    ColSumZero (roundMatrix n d P) ∧
    MatrixRounded n d P (roundMatrix n d P) ∧
    (∀ i j, (n * P i j) / d ≤ roundMatrix n d P i j ∧
      roundMatrix n d P i j ≤
        (if (n * P i j) % d = 0 then (n * P i j) / d else (n * P i j) / d + 1))

structure RoundedMatrix {I J : Nat} (n d : Int) (P : Cycle.Matrix I J) where
  matrix : Cycle.Matrix I J
  rows : ∀ i : Fin I, axisSum J (matrix i) = 0
  cols : ∀ j : Fin J, axisSum I (fun i => matrix i j) = 0
  rounded : ∀ i j, Rounded n d (P i j) (matrix i j)

def certifiedRound {I J : Nat} (n d : Int) (P : Cycle.Matrix I J)
    (hd : 0 < d)
    (rows : ∀ i : Fin I, axisSum J (P i) = 0)
    (cols : ∀ j : Fin J, axisSum I (fun i => P i j) = 0) :
    RoundedMatrix n d P
```

加えて統合段階 2・3 で使う次の補助定理を同じファイル内で証明した。

- **個別射影と差の周辺和保存**：`roundMatrix_rowSum`, `roundMatrix_colSum`, `roundMatrix_balanced`, `roundMatrix_rounded`, `sub_rowSum`, `sub_colSum`
- **ステップごとの性質**：`exists_other_frac`（非整数辺の次数1排除）、`findCycle_some`（非整数辺がある限り有効な単純偶閉路を抽出）、`cycleStep_pos`（移動幅の正値性）、`applyCycle_rowSum` / `applyCycle_colSum`（周辺和保存）、`applyCycle_inBox`（床・天井箱の保存）、`applyCycle_fracCount_lt`（非整数辺数 `fracCount d V` の真の減少）
- **整数到達点の一意性と境界・特殊ケース**（いずれも周辺和仮定なしで成立）：
  - `rounded_unique_int`：`0 < d` かつ `n * p = d * m` のとき `Rounded n d p q` を満たす整数は `q = m` に一意
  - `roundMatrix_zero_num`：`roundMatrix 0 d P = (fun _ _ => 0)`（時刻 `t = 0`）
  - `roundMatrix_self_den`：`0 < d → roundMatrix d d P = P`（時刻 `t = 1`）
  - `roundMatrix_den_one`：`roundMatrix n 1 P = (fun i j => n * P i j)`（`d = 1`）
  - `roundMatrix_zero_matrix`：`roundMatrix n d (fun _ _ => 0) = (fun _ _ => 0)`（零行列）

## 証明の構成と使った仮定

1. **仮定の範囲**。主定理 `roundMatrix_spec` が仮定するのは `0 < d`、`RowSumZero P`、`ColSumZero P` のみ（`I, J : Nat` は `0, 1` を含む任意自然数、`n : Int` と `P` の成分は正・零・負の任意整数）。
2. **分子単位での箱管理**。初期行列 `V₀ i j = n * P i j` に対し、Lean のユークリッド除算（`0 < d` で常に `d * (v / d) + v % d = v` かつ `0 ≤ v % d < d`）を用いて `boxLow d v₀ = d * (v₀ / d)` と `boxHigh d v₀ = if v₀ % d = 0 then d * (v₀ / d) else d * (v₀ / d) + d` を定める。これにより負の成分も同じ不等式で統一的に扱える。
3. **非整数辺の偶閉路探索**。各行・各列の和が `0`（したがって `d` の倍数）であることから、ある辺で `V i j % d ≠ 0` なら同じ行に別の非整数列、同じ列に別の非整数行が必ず存在する（`exists_other_frac`, `findOtherFrac_some`）。直前辺への逆戻りを禁じて交互経路を伸ばし、既訪問列に当たればその列まで、既訪問行に当たればその行の直前までを切り出すことで `Cycle.boundary` 形式の単純偶閉路を得る（`walkCycle_some`）。相異なる行数は高々 `I` なので燃料 `I` で必ず閉路に達する。
4. **最小距離での交互加減と終了性**。抽出した偶閉路上で `+1` 辺には `d - (V i j % d)`、`−1` 辺には `V i j % d` を境界までの距離として最小値 `cycleStep d V c` を取る。全距離が正なので移動幅は正の整数であり、`Cycle.boundary` の行和・列和ゼロ性から周辺和 `0` が保たれ、全セルが `[boxLow, boxHigh]` に留まる。最小値を与える辺が新たに `d` の倍数になる一方、既に `d` の倍数だったセルは閉路外にあるため不変であり、非整数セル数 `fracCount d V ≤ I * J` が真に減少する。最終的に全成分が `d` で割り切れ、`Q i j = V i j / d` が周辺和ゼロと共通丸め述語を満たす。

## 検証手順と有限範囲の実行確認

共有ファイル `lakefile.toml` は統合担当が管理するため変更せず、`problems/001-minus-one/lean` ディレクトリで以下により単体型検査・公理検査・有限実行確認を行った（Lean 4.19.0）。

1. **単体型検査**：`lake build` 済みの環境で `lake env lean MatrixRounding.lean` を実行し、エラー・警告なしで通過。
2. **依存公理検査**：一時出力先に `.olean` を生成し、`#print axioms` を確認した。
   - `roundMatrix`：**依存公理なし**（完全計算可能）
   - `roundMatrix_spec`, `certifiedRound`：`propext`, `Classical.choice`, `Quot.sound`（`sorryAx` なし）
   - `roundMatrix_zero_num`, `roundMatrix_self_den`, `roundMatrix_den_one`, `roundMatrix_zero_matrix`, `rounded_unique_int`：`propext`, `Quot.sound`
3. **有限範囲の計算確認**（正負混合の `3×4` 行列、`TimeGrid`・`SignedCycles` との接続、および `d=1`・`n=0`・`n=d`・零行列・サイズ `0×3`）：

```lean
import MatrixRounding
import TimeGrid
import SignedCycles

open MinusOne MinusOne.Cycle MinusOne.MatrixRounding

example (n d p q : Int) :
    MinusOne.MatrixRounding.Rounded n d p q = MinusOne.TimeGrid.Rounded n d p q := rfl

private def p34 : Matrix 3 4 := fun i j =>
  ([[3, -2, -1, 0], [-1, -1, 3, -1], [-2, 3, -2, 1]] : List (List Int))[i.val]![j.val]!

private def q34 := roundMatrix 2 5 p34
#eval List.ofFn (fun i : Fin 3 => List.ofFn (fun j : Fin 4 => q34 i j))
-- 出力: [[2, -1, -1, 0], [-1, 0, 2, -1], [-1, 1, -1, 1]]
#eval decide (RowSumZero q34 ∧ ColSumZero q34 ∧ MatrixRounded 2 5 p34 q34)
-- 出力: true

private def qL := certifiedRound 1 3 p34 (by decide) (by decide) (by decide)
private def qR := certifiedRound 2 3 p34 (by decide) (by decide) (by decide)
#eval (MinusOne.SignedCycles.certifiedDecomposition
  (fun i j => qR.matrix i j - qL.matrix i j)
  (sub_rowSum qR.rows qL.rows)
  (sub_colSum qR.cols qL.cols)).cycles.map (fun c => (c.row, c.col, c.rest))
-- 出力: [(2, 1, [(0, 0)]), (2, 3, [(1, 2)])]

#eval decide (∀ i j, roundMatrix 3 1 p34 i j = 3 * p34 i j)  -- true
#eval decide (∀ i j, roundMatrix 0 5 p34 i j = 0)            -- true
#eval decide (∀ i j, roundMatrix 5 5 p34 i j = p34 i j)      -- true
#eval decide (∀ i j, roundMatrix 2 5 (fun (_ : Fin 3) (_ : Fin 4) => (0 : Int)) i j = 0) -- true
#eval decide (∀ (i : Fin 0) (j : Fin 3), roundMatrix 2 5 (fun _ _ => (0 : Int)) i j = 0) -- true
```

## 残った論点と次の具体的な手順

- `V-013` 全体の Lean 定理（任意端点表 `X, Y` に対する `replay X moves = some Y`）は統合段階の作業として残る。
- 統合担当での次の手順：
  1. `lakefile.toml` の `defaultTargets` と `[[lean_lib]]` に `MatrixRounding` を追加して `lake build` する。
  2. 段階 2（`PrefixSafety.lean`）：各内部層境界 `l` の累積差 `P l` に `roundMatrix n d (P l)`（または `certifiedRound`）を適用し、端境界をゼロと置いて三次元表を復元する。`roundMatrix_zero_num` と `roundMatrix_self_den` により時刻 `0` と `1` での端点一致 `Z = X`, `Z = Y` が直ちに従う。
  3. 段階 3・4：隣接分点 `h/M`, `(h+1)/M` の丸め状態 `Q左, Q右` を `TimeGrid.midpoint` で共通中点 `(2h+1)/(2M)` の丸め箱へ埋め込み、差 `Q右 − Q左` に `sub_rowSum` / `sub_colSum` を添えて `SignedCycles.certifiedDecomposition` と `Cycle.generate_replay` へ渡す。
