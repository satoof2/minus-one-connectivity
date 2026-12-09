# V-013 担当 A　符号付き閉路の抽出と分解証明書

[分担仕様](2026-12-09-lean-parallel-plan-v013e.md)・[実装](../lean/SignedCycles.lean)

## Lean で証明した範囲

名前空間は MinusOne.SignedCycles。decompose (H : Cycle.Matrix I J) : Option (Certificate H) は計算可能。成功した場合、cycles の各要素は Cycle.boundary に渡せる起点行・初列・訪問列と二つの Nodup 証明を持つ。exactSum は境界の成分別総和が H と等しいこと、prefixes は任意の接頭部分の総和が 0 と H の間にあること、steps は各更新がその時点の残差と同符号で残差を越えないことを証明する。零行列の分岐は空列を返す。再帰の停止尺度 mass は成分の絶対値の総和。

residualMargins は任意の整数行列から一つの閉路境界を引いても行和・列和が変わらないことを示す。negativeInRow と positiveInCol はそれぞれ行和または列和がゼロであるという仮定の下で、逆方向に歩く際の次の辺の存在を示す。これらに軸長の下限は不要。

## 有限実行と再現

lean ディレクトリ、Lean 4.19.0 で lake build の後に lake env lean SignedCycles.lean。有限例は同ファイルの一時コピーの末尾に以下を追加して lake env lean で実行する。

```lean
open MinusOne MinusOne.Cycle MinusOne.SignedCycles
private def ring (n : Nat) (w : Int) : Matrix n n := fun i j =>
  (if i.val = j.val then w else 0) - (if (i.val+1)%n = j.val then w else 0)
#eval ([0,1,2,3,5,8].flatMap fun n => ([-3,0,2] : List Int).map fun w =>
  (n,w,(decompose (ring n w)).map (fun x => x.cycles.length)))
```

18組すべて成功。n が 0,1 または w が 0 のとき空列、残りは |w| 個の閉路。

## 残った証明と次の手順

A の一般入力での成功定理は未完了。walk は逆向きに正辺のリストを伸ばし、列の初回重複ならその列まで、行の初回重複ならその行の直前までを切り出す。次に「正辺リストの行列は各々重複なし、隣り合う正辺を負辺が結ぶ」という不変条件を置く。二つの切り出しが pack を通ること、行を新しく追加するごとに未訪問行が減り燃料 I+1 で足りることを示す。その境界が各使用セルに正負の単位を与えることから、decompose の成分別検査と mass の真の減少を導く。residualMargins を用いて再帰に渡せば、行和・列和ゼロなら some を返すという統合用定理が得られる。V-013 の判定変更は提案しない。
