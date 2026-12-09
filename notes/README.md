# Research Notes Archive / 研究ノートアーカイブ

This directory archives the chronological derivation notes, intermediate special-case proofs, counterexamples to single-midpoint approaches, and Lean formalization logs produced during the development of the main theorem. For the self-contained presentation of the main result and formal specification audit, see [`../README.md`](../README.md) and [`../docs/`](../docs/).

主定理の導出過程で作成された中間クラスの証明、単一中継表に対する反例、および Lean 4 形式化作業の記録一式をアーカイブしています。整理済みの主結果・証明・仕様照合については [`../README.md`](../README.md) および [`../docs/`](../docs/) を参照してください。

- [problem.md](problem.md) / [verification.md](verification.md) — Exploration summary and verification checklist (`V-001`–`V-013`) / 探索時の問題整理と検証一覧
- [2026-12-09-prefix-rounding-proof.md](2026-12-09-prefix-rounding-proof.md) — Original constructive proof note via cumulative layer rounding / 層の累積差の丸めによる一般構成的証明ノート
- [2026-12-09-two-layers.md](2026-12-09-two-layers.md) — Two-layer ($2 \times J \times K$) constructive proof and optimality of the $-1$ bound / 二層の構成的証明と緩和幅 $1$ の最適性
- [2026-12-09-no-common-midpoint.md](2026-12-09-no-common-midpoint.md) — $5 \times 5 \times 5$ example without a single common signed midpoint / 共通の符号付き中継表が存在しない $5 \times 5 \times 5$ の例
- [2026-12-09-four-cube.md](2026-12-09-four-cube.md) — Proof for $4 \times 4 \times 4$ via the 15 Markov basis symmetry classes / マルコフ基底15型による $4 \times 4 \times 4$ の別証明
- [2026-12-09-lean-connectivity-v013l.md](2026-12-09-lean-connectivity-v013l.md) — Lean integration summary / Lean 最終統合記録
- [2026-12-09-lean-reverification-v013-013a.md](2026-12-09-lean-reverification-v013-013a.md) — Clean-build reverification and $5 \times 5 \times 5$ independent replay / クリーンビルド再検証と独立再生記録
- [2026-12-09-lean-spec-audit-v013-013a.md](2026-12-09-lean-spec-audit-v013-013a.md) — Specification audit against Yoshida–Barnhill Conjecture 14 / Yoshida–Barnhill 予想14との仕様照合監査
