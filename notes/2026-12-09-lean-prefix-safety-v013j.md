# V-013　担当 D 復元表の安全性

[統合計画](2026-12-09-lean-integration-handoffs-v013i.md)の D は完了。[PrefixSafety.lean](../lean/PrefixSafety.lean) の interval_safe は非負端点 X,Y、整数時刻 0≤n≤d, d>0、累積差 P=cumulative X Y の箱内の任意状態 Q を仮定する。各位置 i,j と任意の層区間 [u,v) について restore X Q の区間和は−1以上。空区間や表の両端も含み、周辺和一致や Q の境界値は仮定しない。

区間の端点表の和を A,B とし、境界誤差を e_b=dQ_b−nP_b とすると、復元区間和 Z は dZ=(d−n)A+nB+e_v−e_u を満たす。A,B≥0 と −d<e_b<d より dZ>−2d、従って整数 Z≥−1。restore_interval が区間和の望遠和化、cumulative_succ が一層増分を与える。

E へ渡す入口は名前空間 MinusOne.Prefix の restore_safe と restore_pairSafe。後者は l : Pair K と l.neg.val=l.pos.val+1 を受け、正側が下の層となる向きの Cycle.PairSafe l を返す。F は cumulative_succ または cumulative_eq を端点復元に使える。

再現は lean ディレクトリで lake build、lake env lean --stdin に import PrefixSafety と上の三つの下限定理の #print axioms を渡す。Lean 4.19.0 の既定ビルド成功。三定理の依存は propext, Classical.choice, Quot.sound のみ。次は E の各接頭状態の InBox 証明にこれら二つの系を適用する。一般経路の合成は未了。
