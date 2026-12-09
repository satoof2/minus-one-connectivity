# V-013 担当 E　単一内部境界の閉路列から基本移動列への構成

[問題定義](../problem.md)・[要検証事項](../verification.md)・[一般証明](2026-12-09-prefix-rounding-proof.md)・[統合計画と引継ぎ](2026-12-09-lean-integration-handoffs-v013i.md)・[Lean 実装](../lean/BoundaryPath.lean)

## 判定と統合用の型

`V-013` 統合計画における担当 E（`BoundaryPath.lean`）の完了条件はすべて成立。未証明箇所（`sorry` / `sorryAx`）はない。インポートは `PrefixModel` と `SignedCycles` のみに限定し、`PrefixSafety` は直接 import せず安全条件のコールバック引数として受け取る仕様を守っている。

名前空間 `MinusOne.BoundaryPath` の公開定義・主要定理は以下の通り。

```lean
def adjLayers {K : Nat} (b : Fin (K + 1)) (hb0 : 0 < b.val) (hbK : b.val < K) : Pair K

theorem adjLayers_adj {K : Nat} (b : Fin (K + 1)) (hb0 : 0 < b.val) (hbK : b.val < K) :
    (adjLayers b hb0 hbK).neg.val = (adjLayers b hb0 hbK).pos.val + 1

abbrev prefixState {I J K : Nat} (Q : Prefix.State I J K) (b : Fin (K + 1))
    (pre : List (SignedCycles.Circuit I J)) : Prefix.State I J K :=
  Prefix.replaceAt Q b (fun i j => Q b i j + SignedCycles.total pre i j)

theorem replaceAt_inBox {I J K : Nat} {n d : Int}
    {P Q : Prefix.State I J K} {b : Fin (K + 1)} {T : Cycle.Matrix I J}
    (hQ : Prefix.InBox n d P Q)
    (hT : MatrixRounding.MatrixRounded n d (P b) T) :
    Prefix.InBox n d P (Prefix.replaceAt Q b T)

theorem prefixState_inBox {I J K : Nat} {n d : Int}
    {P Q : Prefix.State I J K} {b : Fin (K + 1)} {T : Cycle.Matrix I J}
    (hQ : Prefix.InBox n d P Q)
    (hT : Prefix.InBox n d P (Prefix.replaceAt Q b T))
    (cert : SignedCycles.Certificate (fun i j => T i j - Q b i j))
    (pre post : List (SignedCycles.Circuit I J))
    (hsplit : cert.cycles = pre ++ post) :
    Prefix.InBox n d P (prefixState Q b pre)

theorem restore_replaceAt_add {I J K : Nat}
    (X : Table I J K) (Q : Prefix.State I J K)
    (b : Fin (K + 1)) (hb0 : 0 < b.val) (hbK : b.val < K)
    (V C : Cycle.Matrix I J) :
    Prefix.restore X (Prefix.replaceAt Q b (fun i j => V i j + C i j)) =
      Cycle.shift (adjLayers b hb0 hbK) C (Prefix.restore X (Prefix.replaceAt Q b V))

def transitionOfDiffMargins {I J K : Nat}
    {n d : Int} {P : Prefix.State I J K}
    (X : Table I J K) (Q : Prefix.State I J K)
    (b : Fin (K + 1)) (hb0 : 0 < b.val) (hbK : b.val < K)
    (T : Cycle.Matrix I J)
    (hH_rows : ∀ i : Fin I, axisSum J (fun j => T i j - Q b i j) = 0)
    (hH_cols : ∀ j : Fin J, axisSum I (fun i => T i j - Q b i j) = 0)
    (hQ : Prefix.InBox n d P Q)
    (hT : Prefix.InBox n d P (Prefix.replaceAt Q b T))
    (hsafe : ∀ q : Prefix.State I J K, Prefix.InBox n d P q → Safe (Prefix.restore X q))
    (hpair : ∀ q : Prefix.State I J K, Prefix.InBox n d P q →
      Cycle.PairSafe (adjLayers b hb0 hbK) (Prefix.restore X q)) :
    { ms : List (Move I J K) //
      Valid (Prefix.restore X Q) ms (Prefix.restore X (Prefix.replaceAt Q b T)) }

def transition {I J K : Nat}
    {n d : Int} {P : Prefix.State I J K}
    (X : Table I J K) (Q : Prefix.State I J K)
    (b : Fin (K + 1)) (hb0 : 0 < b.val) (hbK : b.val < K)
    (T : Cycle.Matrix I J)
    (hQ_rows : MatrixRounding.RowSumZero (Q b))
    (hQ_cols : MatrixRounding.ColSumZero (Q b))
    (hT_rows : MatrixRounding.RowSumZero T)
    (hT_cols : MatrixRounding.ColSumZero T)
    (hQ : Prefix.InBox n d P Q)
    (hT : Prefix.InBox n d P (Prefix.replaceAt Q b T))
    (hsafe : ∀ q : Prefix.State I J K, Prefix.InBox n d P q → Safe (Prefix.restore X q))
    (hpair : ∀ q : Prefix.State I J K, Prefix.InBox n d P q →
      Cycle.PairSafe (adjLayers b hb0 hbK) (Prefix.restore X q)) :
    { ms : List (Move I J K) //
      Valid (Prefix.restore X Q) ms (Prefix.restore X (Prefix.replaceAt Q b T)) }
```

あわせて `replay_spec` を経由した `transitionOfDiffMargins_replay`・`transition_replay` および `valid_append` を公開した。

## 証明の構成と使った仮定

1. **接頭状態の箱保存（`rounded_of_between`, `prefixState_inBox`）**。境界 `m ≠ b` では `prefixState Q b pre m = Q m` より `hQ` から即座に従う。境界 `b` では `Q b i j` と `T i j` がともに `Rounded n d (P b i j)` を満たし（これより `0 < d`）、`Certificate.prefixes` から `total pre i j` が `0` と `T i j - Q b i j` の間にあるため、`Q b i j + total pre i j` は `Q b i j` と `T i j` の間に入り、同じ丸め不等式 `-d < d * q - n * p < d` を満たす。正方向・負方向のいずれの差でも同じ補題で処理される。
2. **内部境界更新と二層シフトの一致（`restore_replaceAt_add`, `restore_prefixState_step`）**。内部境界 `b`（`0 < b.val < K`）に `C` を加えると、`k.succ = b ↔ k.val = b.val - 1` の層（`pos`）に `+C`、`k.castSucc = b ↔ k.val = b.val` の層（`neg`）に `-C` が加わり、他の層は変化しない。これは `Cycle.shift (adjLayers b hb0 hbK) C` と全セルで一致する。
3. **閉路列に沿った基本移動列の連結（`generateAlong`, `transitionOfDiffMargins`）**。`H = T - Q b` に `SignedCycles.certifiedDecomposition` を適用し、閉路 `c` ごとに前後の接頭状態 `pre` と `pre ++ [c]` の `InBox` 性からコールバック `hsafe`・`hpair` で `Safe` と `PairSafe` を得て `Cycle.generate` を呼ぶ。`Valid` を `valid_append` で連結し、始点 `total [] = 0`（`prefixState_nil`）と終点 `total cert.cycles = T - Q b`（`cert.exactSum` による `prefixState_all`）で `Valid (restore X Q) ms (restore X (replaceAt Q b T))` を得る。

## 検証手順と有限範囲の実行確認

共有ファイル `lakefile.toml` は統合担当に委ねて変更せず、`problems/001-minus-one/lean` で `lake build` 後 `lake env lean BoundaryPath.lean` による単体型検査がエラー・警告なしで通過することを確認した（Lean 4.19.0）。

一時出力先へ `.olean` を出力した外部ファイルから `#print axioms` と有限実行テストを実施した：
- **依存公理**：
  - `restore_replaceAt_add`, `restore_prefixState_step`：`propext`, `Quot.sound`
  - `prefixState_inBox`, `transitionOfDiffMargins`, `transition`, `transition_replay`：`propext`, `Classical.choice`, `Quot.sound`（`sorryAx` なし）
- **D（`PrefixSafety`）との実引数接続と有限実行テスト**（`3×3×3` 非負表対、中点 `n=1, d=2`、内部境界 `b=1` に `Prefix.restore_safe` と `Prefix.restore_pairSafe`＋`adjLayers_adj` を直接渡して評価）：
  1. **空の閉路列（`T = Q b`, `H = 0`）**：生成手数 `0`、`replay` による終点一致 `true`。
  2. **正負両方向の更新を含む 6辺閉路の差（`qZero → tMat`）**：途中表で弦セルが `−1` を通る二手 `[(1, 2, 2, 0, 0, 1), (1, 0, 0, 1, 0, 1)]` を生成し、`replay` の終点一致 `true`。
  3. **逆向きの負方向更新（`tMat → qZero`）**：二手 `[(2, 1, 2, 1, 0, 1), (2, 0, 1, 0, 0, 1)]` を生成し、`replay` の終点一致 `true`。

## 残った論点と次の具体的な統合手順

- 統合担当にて `lakefile.toml` に `BoundaryPath` を追加する。
- `Connectivity.lean` では、各時間区間 `h : Fin (gridSize P)` の中点 `(2h+1, 2M)` において、内部境界 `b`（`0 < b.val < K`）を順に走査し、`Prefix.restore_safe` と `fun q hbox => Prefix.restore_pairSafe ... hbox (adjLayers b hb0 hbK) (adjLayers_adj b hb0 hbK)` を `BoundaryPath.transition` に渡して移動列を `valid_append` で連結する。両端境界 `0` と `Fin.last K` は `GridStates.grid_boundaries` により左右ともゼロで一致するため、内部境界の置換完了時点で右分点状態に一致する（`K = 1` では内部境界が空で 0 手のまま一致）。
