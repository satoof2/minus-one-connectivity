# V-013　担当 C 時刻格子

[並行計画](2026-12-09-lean-parallel-plan-v013e.md)の C は単独受入条件を達成。[TimeGrid.lean](../lean/TimeGrid.lean)で有限整数列 ps の非零絶対値の最小公倍数 M を計算し、positive で正値を証明した。格子は整数添字 h=0,…,M、時刻 h/M。midpoint は全区間 h : Fin M、全成分 p ∈ ps、任意の整数 q について、左右どちらかの分点で q が許されれば、中点 (2h+1)/(2M) でも許されることを証明する。

非零 p のとき端点での誤差分子 e=dq−np と分母 d=M はともに |p| の倍数である。したがって両端の余裕 d±e は正なら少なくとも |p|。中点へ半刻動いても厳密な誤差条件を保つ。p=0 は直接処理する。丸め述語は MatrixRounding.Rounded と定義的に一致する。

lean ディレクトリで lake build。lake env lean --stdin から import TimeGrid、#print axioms MinusOne.TimeGrid.midpoint で再現できる。有限例として size [0,-2,3,6] は6、size [0,0] は1。今後は全累積差成分を列挙して所属証明を渡し、一区間の両端に B の丸めを適用してから C・A・PrefixSafety を接続する。一般経路生成の全域性は未検証。
