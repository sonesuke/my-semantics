---
type: concept
title: リポジトリ
description: 最初の成果物と、承認された PR の履歴。大きな親 Issue は、子の PR を集めるブランチを持つ。今の成果物も、Issue と PR の状態も、履歴から求める。
tags: [development, repository]
sources:
  - resource: ./Model.lean
  - resource: ../Developer/Deviation.lean
  - resource: ../PullRequest/Parent.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-29T00:00:00Z" }
---

# リポジトリ

リポジトリ（`Repository`）は、最初の成果物と、承認された PR の履歴（古い順）を持つ。作られたすべての Issue と PR も、記録として持つ。

今の成果物も、Issue と PR の状態も、フィールドとしては持たず、履歴から求める。状態を別に持つと、履歴と食い違い得るためである。

| 求めるもの | 求め方 |
| --- | --- |
| 今の成果物（`Repository.artifact`） | 最初の成果物に、履歴の PR を順に当てる |
| 一貫している（`Repository.Consistent`） | 履歴のどの PR も、その時点の成果物に適用できる |
| PR がマージされた（`Repository.Merged`） | 履歴に含まれる |
| Issue が解決された（`Repository.Resolved`） | その Issue に応えて範囲を届けた PR が、履歴にある |

マージの条件に正しさは求めない。逸脱があれば PR が理由を示し、受け入れるかは承認で判断する。

## 親 Issue のブランチ

大きな親 Issue は、自分のブランチ（`Branch`）を持ち、子の PR をそこに集める。最後に、親の PR で main に入れる（[PR](../PullRequest/pull-request.md)）。

| ブランチが持つもの | 意味 |
| --- | --- |
| 親 Issue（`Branch.issue`） | このブランチで進める親 Issue |
| 分かれた時点の成果物（`Branch.start`） | main から分かれたときの成果物 |
| 子の PR の履歴（`Branch.merged`） | ブランチにマージした子の PR（古い順） |

- ブランチの今の成果物（`Branch.artifact`）は、分かれた時点の成果物に、子の PR を順に当てたもの。子の PR は、これを作った時点の成果物とする。
- 済んだ・Blocked は、どのブランチの成果物に対してかで決まる。子の Issue はブランチの成果物で、親の Issue は main の成果物で決まる。
- ブランチを切る目安は、途中の状態を main に入れたくないとき、子の範囲が変わりそうなとき。ブランチは長く生きるので、main との差を取り込み直す手間がかかる。
- ブランチを持つと、親の PR の承認で必ず振り返ることになる。子をすべて直接 main に入れると、振り返りは、誰かが思い出さないと起きない。

見積もりを超えない PR だけを積み重ねれば、どの時点でもリポジトリの費用は、直前の PR の既定路線を超えない（`Repository.cost_le_default`、[開発者](../Developer/developer.md)）。
