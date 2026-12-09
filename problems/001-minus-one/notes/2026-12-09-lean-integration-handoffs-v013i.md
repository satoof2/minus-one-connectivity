# V-013　A・B・C 受入後の統合計画と引継ぎ

[当初の並行計画](2026-12-09-lean-parallel-plan-v013e.md)・[B までの受入結果](2026-12-09-lean-rounding-review-v013h.md)・[数学的証明](2026-12-09-prefix-rounding-proof.md)。以下の D・E・F は新しい作業の呼称で、検証項目はすべて V-013。既存の A・B・C と Cycle は再実装しない。

共通入口 [PrefixModel.lean](../lean/PrefixModel.lean) を追加し Lean 4.19.0 の既定ビルドで確認した。各セッションにこのノートへのリンクと担当記号を渡せば開始できる。State は Fin (K+1) 上の行列族。層 k の左右の境界は k.castSucc と k.succ。内部境界 b で正の閉路更新を加えると、添字 b−1 の層に加算、b の層から減算される。共通定義 cumulative、restore、InBox、replaceAt を import する。

## D を渡す依頼：復元表の下限

PrefixSafety.lean を専有し、X,Y の非負性、0 ≤ n ≤ d、0 < d、InBox n d (cumulative X Y) Q から Safe (restore X Q) を証明してください。各内部境界 b について二層 b−1,b の Cycle.PairSafe も返してください。一般形は位置 i,j と半開区間 [u,v) の復元値の和が −1 以上。空区間、初層、最終層を含める。始終端の周辺和一致は下限の証明には不要。分母を払った二つの境界誤差がそれぞれ厳密に d 未満で、非負端点の補間から区間和が −2 より大きいことを使う。累積差の一層増分と区間和の望遠和の補題を公開する。旧計画の PrefixSafety、段階2・3に対応。E・F の完成待ちはない。

## E を渡す依頼：一境界の閉路列から基本移動列へ

BoundaryPath.lean を専有。共通 PrefixModel と SignedCycles を import する。内部境界 b、左状態 Q、右側の目標行列 T を受け、H=T−Q b の行・列和ゼロから certifiedDecomposition を呼ぶ。接頭列 pre に対する状態は replaceAt Q b (Q b + total pre) とする（加算は成分ごと）。prefixes を用い、Q と replaceAt Q b T が同じ InBox に入るなら各接頭状態も入ることを証明してください。各閉路の前後の restore の関係を Cycle.shift で証明し、閉路列に沿って Cycle.generate を呼び、実行可能な移動列と Valid の証明を返してください。最後は exactSum で目標と一致する。

D への依存は「箱内の各状態の restore は Safe で、指定二層で PairSafe」という関数引数にする。D のファイルは import せず、統合側でその実引数を渡す。テスト対象は空の閉路列と負方向の更新を含む差。旧計画の段階3の内側で、A と Cycle を接続する担当。

## F を渡す依頼：全分点の状態と中点への移送

GridStates.lean を専有し、PrefixModel、TimeGrid を import する。X,Y の SameMargins から cumulative X Y の各行列の行和・列和ゼロと両端境界ゼロを証明してください。全境界・全セルの成分リスト ps を計算し、各成分の所属証明を与える。M=TimeGrid.size ps、分点添字 s : Fin (M+1) に対し B の roundMatrix による状態を一度定義し、その行列周辺和、両端境界ゼロ、最初と最後の restore が X,Y になることを証明する。隣接分点 h.castSucc,h.succ の両状態を TimeGrid.midpoint で共通中点の InBox に入れる。K=1 と全成分ゼロも量化に含める。旧計画の段階2と段階3の入口で、B と C を接続する担当。D の局所増分補題が未到着でも、分点状態と中点の定理を先に実装できる。重複を避けるため端点 Y の復元のみ、必要なら統合時に D の増分補題で閉じる。

## 統合担当と受入順

1. 各担当は専有ファイルと識別子付き研究ノートを作成。lean ディレクトリで lake build の後 lake env lean 対象.lean を実行し、定理名・型・実行手順を引き継ぐ。共有の lakefile.toml と判定記録は統合担当が反映する。
2. 統合側は、左右の状態の内部境界を順に置き換えるループを作る。同じ中点の箱は各境界を独立に選んでも保たれ、未処理境界は左、処理済み境界は右という不変条件を使う。D を E の引数として渡し、最後に両端境界の一致を使うと一分点区間の経路が閉じる。K=1 では内部境界が空。
3. F の隣接分点にこの区間定理を適用し、区間列の移動列を連結する。最終成果は任意の非負端点 X,Y と SameMargins から計算可能な moves を返し replay X moves = some Y を証明する Connectivity.lean。各軸4以上の系を抽出する。
4. クリーンビルド、最終定理の公理確認、独立検査器での有限例の再生、原文との仮定照合。現在の判定は共通定義のビルドと計画の準備完了。D・E・F の定理と全体の Lean 証明は未了。

D 完了：[復元表の安全性と E・F 用の定理名](2026-12-09-lean-prefix-safety-v013j.md)。

F 完了：[分点状態・端点復元・共通中点の定理](2026-12-09-lean-grid-states-v013k.md)。
