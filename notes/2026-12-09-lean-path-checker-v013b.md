# V-013 経路の形式検証

[計画](2026-12-09-lean-verification-plan-v013a.md)の段階1の主要定理と段階2の局所不等式を [Lean 4.19.0](../lean/MinusOne.lean) で証明した。任意の有限サイズを量化している。replay_spec は移動列の再生が指定終点を返すことと、始点・終点を含め全状態が下限を守ることとの同値。margins は各手が三種類の二次周辺和を保存する定理。safeChordOrder は弦の二層値とその和が各々−1以上なら、安全に一単位を移す向きが存在するという整数不等式。

再現は lean フォルダで lake build。lake env lean --stdin に import MinusOne と各定理の #print axioms を渡して依存を検査した。三定理の依存の和集合は propext, Quot.sound, Classical.choice で、sorryAx は出なかった。

一般の経路生成の全域性は未検証。次は単純偶閉路を相異なる行・列の巡回列で表し、六辺を四辺二つへ割る場合に、元の辺の符号の保存と弦の相殺を証明する。それを長さに関する帰納法へ拡張する。累積差の丸めと分点間の接続は後続段階に残る。
