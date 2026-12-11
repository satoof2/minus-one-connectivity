# V-014　有限反例の Lean 証明を閉じる

**完了。** [検証計画](../V014-counterexample-audit-plan.md) 第4段階の固定反例について、[仮定を残さない主定理](../../lean/V014Load.lean) `Torus12.counterexample_at_12` のビルドと再インポートに成功した。正の2次周辺和を共有する具体的な両端を結ぶどの基本移動列でも、ある接頭辞の総赤字は2以上になる。

| 判定対象 | 検証方法と結果 |
|---|---|
| 有限反例の再構築 | 独立実装で全1,327,104セルを検査。総数は各端点23,088で、辺残差の列負荷の最大は2。[集計値](../../audit/v014_independent_result.json) |
| 全経路の紙の証明 | 独立査読で、整数中間表に対する5段階の含意が成立。[導出](../V014-proof-review.md) |
| Lean の有限反例 | `m=12`、倍率1。最終の残差負荷と主定理は、このセッションでビルドした。定理型・公理・再現手順は下記。 |
| 一般の `m`、正整数倍率、288立方表 | 紙の独立査読で各導出が成立。[派生主張の査読](../V014-proof-review.md) |

## 確認済み

- 基準版は HEAD `fc2eb2a9acbde7961dfecd1248a1b3ab9d22a4d9`。Python 3.15.2、NumPy 2.5.5、assert 有効。既存検算器を倍率1・100で実行し、両方で全1,327,104セル、重み0〜4、最大負荷2、最小周辺成分1・100を確認した。
- [独立再構築の出力](../../audit/v014_independent_result.json)と[紙の証明の査読](../V014-proof-review.md)を保存した。
- 境界下界を [動的計画法](../../audit/v014_boundary_dp.py) でも照合した。境界11以下なら混在する水平行は5本以下なので、一様な行を先頭に移し、必要なら内外を交換して空行にできる。同じ行の U/L 面数を u,v とすると、二つの完全マッチングは合わせて少なくとも 2|u−v| 本の境界辺を持ち、混在行なら水平閉路だけで2本以上ある。行間のマッチングにも対応する個数差の絶対値を課し、最終行と先頭行の間も数えた。この緩和で空行側から数えた所属面数の最大は19。初回通過では内外とも137面以上なので両立しない。再現は `python3 audit/v014_boundary_dp.py`。
- Lean 4.19.0 で `safe_of_deficit_le_one`、`replay_of_peak_le_one`、`first_crossing` を確認。各補題の `#print axioms` は `[propext, Quot.sound]`。V015Spec.olean を含む既存ビルドのある lean ディレクトリで `lake env lean V014Counterexample.lean` を実行した。

- 寸法に依存しない3補題を追加した。`weighted_sum_of_sameMargins` は3種の周辺和の一致から重み和の保存を導く。`leakage_bound` は整数重み0〜4、重み和0の下で正重みセルの絶対質量を総赤字の5倍以下に抑える。`residual_bound` はさらに残差列の絶対値和が正重みセルで2以下、他で0という条件から、辺残差の絶対値の総和を総赤字の10倍以下に抑える。Lean 4.19.0 で全ファイルを検査し、追加3補題の使用公理はいずれも `[propext, Quot.sound]`。

- `pairing_edgeResidual` は各辺の係数から U/L の面セルの係数を引いた残差を表に作用させ、辺の線形量から両面の値を引いた式に一致することを示す。`boundary_bound` は辺の基準値を任意の整数に取り、境界の両向きの不一致を数え、総赤字の10倍上界を導く。
- `peak_not_le_one_of_boundary` は所属数の初回通過を取り、同じ時刻の境界下界12と上界から `¬ PeakLE x ms 1` を導く。具体例の所属数・境界評価は引数。今回の3補題も Lean 4.19.0 で通り、各使用公理は `[propext, Quot.sound]`。

- `Torus12.faceCell` は12×12の各格子点から U/L の面セルを構成する。各色内の頂点番号は x 優先の辞書順で、行は A の0〜47、列は B の48〜95、面の層は C の0〜47。両端は対角・補助層の指定行・各側の面セルの和集合の指示表。`faces_nodup` と `endpoint_sizes` は具体的な面リストについてカーネルで計算し、重複なし、始点0面・終点288面を確認する。
- `endpoint_nonnegative` と `endpoint_positive` は両端の非負性と全3方向の正値性を与える。行層・列層には対角セル、行列には指定行の補助層を取る。
- `size_step` は任意の整数表と基本移動を対象に、8セル以外で面の所属が保存されることと面セルの重複がないことから、所属数の増加を8以下に抑える。`crossing_of_replay` はこの具体的な両端を結ぶ任意の replay に、所属数144〜151の接頭辞を与える。Lean 4.19.0 でファイル全体の検査に成功。使用公理は `endpoint_sizes` が `[propext, Quot.sound]`、`size_step` と `crossing_of_replay` が `[propext, Classical.choice, Quot.sound]`。

- `endpoint_sameMargins` は共有セル（対角と補助層の指定行）を取り除き、各周辺成分を面リストの射影での出現回数に帰着する。U と L の IJ・IK・JK 射影がそれぞれ順列であることを Lean カーネルで検査した。`endpoint_reachable` はこの周辺和一致と非負性から既存の `Connectivity.generate_replay` により両端間の replay の存在を示す。
- 具体的な費用・ポテンシャル・重みを `cost`、`potential`、`weight` に定義した。`weight_range` は全セルで0〜4、`endpoint_balance` は両端の重み和が0であることを示す。`concrete_leakage` は同じ周辺和をもつ任意の整数表で正重みセルの絶対質量が総赤字の5倍以下であることを示す。`leakage_at_prefix` は各基本移動の周辺和保存を使い、始点からの任意の移動列の各接頭辞にこの評価を適用する。Lean 4.19.0 で全ファイルの検査に成功。`endpoint_balance` と `prefix_balance` の使用公理は `[propext, Quot.sound]`、その他の今回表示した定理は `[propext, Classical.choice, Quot.sound]`。

- 432辺を U 面の格子点と3方向で番号付けし、隣接 L 面を同じ正方形、東隣、南隣から選んだ。`edge_incidence` は432個の辺のキーに重複がなく、各キーが指定した U/L 両面に属することを検査する。
- `edgeValue_start` は対角・補助行からの周辺成分と U 面リストの射影の出現回数を足して、各辺の線形量が始点で1になることを示す。`edgeValue_at_prefix` は任意の基本移動列の接頭辞で同じ値を保証する。`pairing_edgeCoeff` は各セルの係数を表に掛けて合計すると、周辺和で定義したこの線形量に一致することを証明する。
- `counterexample_of_bounds` は具体的な表と辺について、残差列の条件 `ResidualLoadBound` と、所属面数144〜151での `boundarySize` の下界12を引数に取り、`CounterexampleAt12` を導く。Lean 4.19.0 で `lake env lean -j1 V014Counterexample.lean` が成功。432辺の照合は36辺ずつ12行に分けてカーネルで計算する。`edge_incidence`、`pairing_edgeCoeff` の使用公理は `[propext, Quot.sound]`、`edgeValue_at_prefix`、`boundary_at_prefix`、`counterexample_of_bounds` は `[propext, Classical.choice, Quot.sound]`。

- [V014Boundary.lean](../../lean/V014Boundary.lean) の `torus_boundary_lower` は任意の整数表について `144 ≤ size z ≤ 151` から `12 ≤ boundarySize z` を導く。水平・垂直それぞれの12閉路は全288面を分割する。各族の閉路辺に残りの一方向を足すと432辺全体の順列になること、折り返しを含む各ステップが辺の両端を結ぶことをカーネルで照合した。混在閉路あたり境界2辺以上という計数から、混在水平閉路が5本以下なら全内・全外の水平閉路が存在し、全垂直閉路が混在することを示した。
- `counterexample_of_load : ResidualLoadBound → CounterexampleAt12` が成功。上記2定理の `#print axioms` はともに `[propext, Classical.choice, Quot.sound]`。
- [V014Load.lean](../../lean/V014Load.lean) は、各層を9,216ビットの盤に写し、432辺の残差を集計する。各辺で符号別の項を合わせてから相殺し、同一符号の項の重複と、3本目の非零残差を失敗ビットに残す。`scan_sum` は失敗ビットが立たないセルについて、1本目・2本目のビットの和が元の `edgeResidual` の絶対値和に一致することを証明する。`zero_covered` で重みが0のセルを覆い、それらのセルでは1本目・2本目の両方が消えることも検査する。層0〜47は元の層、48〜143は補助層で、判定は両方に同じ係数定義を使う。

全144層を12層ずつの補題に分けて `decide +kernel` で検査し、`residual_load : ResidualLoadBound` を得た。これを `counterexample_of_load` に適用した主定理には証明書引数がない。生成した `.olean` を別の Lean プロセスでインポートし、両定理の使用公理を再確認した。

```text
'MinusOne.V014.Torus12.residual_load' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinusOne.V014.Torus12.counterexample_at_12' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 再現と定理型

リポジトリの `lean` ディレクトリで、固定済みの `leanprover/lean4:v4.19.0` を用いて実行する。

```sh
lake build Connectivity
lake env lean -j1 -o .lake/build/lib/lean/V015Spec.olean V015Spec.lean
lake env lean -j1 -o .lake/build/lib/lean/V014Counterexample.olean V014Counterexample.lean
lake env lean -j1 -o .lake/build/lib/lean/V014Boundary.olean V014Boundary.lean
lake env lean -j1 -o .lake/build/lib/lean/V014Load.olean V014Load.lean
```

主定理の型は `MinusOne.V014.Torus12.counterexample_at_12 : MinusOne.V014.CounterexampleAt12`。命題を展開すると次のとおり。

```lean
∃ x y : Table 96 96 144, Prefix.Nonnegative x ∧ Prefix.Nonnegative y ∧
  Prefix.SameMargins x y ∧ PositiveMargins x ∧ PositiveMargins y ∧
  ∀ ms, replay x ms = some y → ¬ PeakLE x ms 1
```

総赤字1以下を保つ任意の符号付き基本移動列は `replay_of_peak_le_one` により replay できる。従って任意の整数中間表を許しても、終点に到達する列には総赤字2以上の接頭辞がある。

最終検査用ソースの SHA-256 は以下のとおり。

```text
02e9d9f69521b3c721fc9fffeda8166f3af5c4f11e3d9f713bcc1f345ff3b288  lean/V014Counterexample.lean
fa3b2c48417d5e7ff3ffd848d02f68b9745dbedce25c1cd644472d6fe1880190  lean/V014Boundary.lean
9cde3ae337b41f56837e5ad61c899a2a31e62245f6b8fe28f74043bdd0399aa2  lean/V014Load.lean
```

## 開始時の SHA-256

```text
ab2a9d690967e00cf88a56a592a1da0b77f6b4c40a0e6530f4a324901c7cbf7f  notes/V014-counterexample-audit-plan.md
806c2e21d349125ab3a91c499e90d5d606808c049190e173562b0f2f8a7e8f5a  notes/V014-positive-counterexample.md
2cb1aa93ad253f16cb52ef746f7ad8e0ca2104d0b1e34f68c3fee9ac63c6e3b8  audit/v014_positive_obstruction.py
aca5b79a2003f47aefc28a528e964c71e6faa98c6a25b694f2e14372f9831a3f  lean/MinusOne.lean
b022f37ed9838c8f806f530cda6f0e4fb22a48f02675b46aa840a67e017bf874  lean/V015Spec.lean
55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea  lean/lean-toolchain
```
