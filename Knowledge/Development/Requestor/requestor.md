---
type: concept
title: Requestor
description: Issue の書き手で、なぜ（要求の価値）を持つ。Issue の構造を健全に保ち、取りかかれる仕事をキックし続ける。PR のマージや Issue の書き換えのたびに確かめ、崩れていれば Issue を書き換えて直す。取りかかれる Issue がなければ、分解する・詰める・前提の Issue を立てることで作り出す。子を持つ Issue は、親の PR で振り返ってから閉じる。
tags: [development, requestor, issue]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-29T00:00:00Z" }
---

# Requestor

Requestor（`Requestor`）は、Issue の書き手。なぜ（要求の価値）を持ち、要件を書き、詰め、分解する。Issue の構造を健全に保ち、取りかかれる仕事をキックし続ける。

## 開発の役割

| 役割 | 書くもの | 読むもの | すること |
| --- | --- | --- | --- |
| Requestor | [Issue](../Issue/issue.md) | ― | なぜを持ち、要件を書き、構造を保ち、仕事をキックする |
| [開発者](../Developer/developer.md) | PR | Issue | Issue に応えて PR を書く。ルールとソースを読む費用を払う |
| 承認者（[PR](../PullRequest/pull-request.md)） | ― | Issue・PR | PR を受け入れるかを、開発者たちに代わって判断する |

- PR の書き手が開発者で、読者が承認者であるのと並んで、Issue の書き手が Requestor で、読者が実装する人（開発者）と承認者である。leaf の Issue の書き手は、内容が leaf の Issue を表すように書く（`Issue.Leaf.Describes`、[Issue](../Issue/issue.md)）。PR の書き手が、内容が PR を表すように書く（`PullRequest.Describes`）のと同じ形である。
- 承認者が要求の価値を判断するときの拠り所は、Requestor が書いたなぜである。
- 良い親 Issue は、一度満たせば終わりではない。PR のマージや Issue の書き換えで崩れ得るので、書き手が保ち続ける。
- 取りかかれる Issue をキックすることと、仕事が流れているかを見ることも、自分の要求を進めることなので、Requestor の務めに含める。
- 誰が Issue を書き換えてよいかの権限と統制は、扱わない。

## 確かめる時点

リポジトリが変わる一歩（`Repository.Step`）が、確かめる時点になる。

| 一歩 | 崩れ得るもの |
| --- | --- |
| PR の承認と実行（`Repository.Step.approve`） | 済んだ子・Blocked が外れた子が変わる。範囲を変えた PR なら、引き受けなかった要件の行き先がなくなる |
| Issue の書き換え（`Repository.Step.rewrite`） | 子が親を覆うか、子の順番 |

## 確かめること

| 確かめること | 中身 |
| --- | --- |
| 健全（`Repository.Healthy`） | 済んでいない親 Issue は、どれも今の成果物で良い親 Issue である |
| 行き先がある（`Repository.Rehomed`） | 範囲を変えてマージされた PR の、引き受けなかった要件（`PullRequest.uncoveredAtoms`）のうち親の要件であるものは、開いている子が引き受けている |
| 振り返った（`Repository.Retrospected`） | 上へ取り込まれた短命の統合ブランチ（[リポジトリ](../Repository/repository.md)）は、どれも親のブランチで、対応する親 Issue に応える親の PR（[PR](../PullRequest/pull-request.md)）で上へ入った |
| 取りかかれる（`Repository.Ready`） | 開いていて、仕掛り可能（`Issue.StartableAt`）で、応える PR がまだ開いていない |
| 流れている（`Repository.Flowing`） | 済んでいない Issue が残っていれば、取りかかれる Issue か、開いている PR がある |

- 行き先を作るには、引き受けなかった要件を別の子に移すか、親から外す。親の要件でなくなれば、行き先は要らない。
- 子を持つ Issue は、親の PR が main に入って解決される。親の PR は、子と承認された PR の表と、取りこぼしの行き先を持ち、文書に振り返りの節を持つ。Requestor は、親の PR を出して振り返る。親のブランチを持たない（逸脱した）親 Issue だけは、子がすべて解決されれば解決され、振り返りは抜ける。
- 範囲を変えていない PR には、引き受けなかった要件がないので、行き先は要らない（`Repository.rehomed_of_not_rescoped`）。

## 手当て

取りかかれる Issue がなければ、作業可能でない理由を見て、手当て（`Requestor.Remedy`）をする。開いていて、済んでおらず、leaf で、応える PR もないのに取りかかれない Issue は、詰め終わっていないか、Blocked かのどちらかである（`Repository.not_ready_cases`）。

| 作業可能でない理由 | 手当て |
| --- | --- |
| 大きすぎる | 分解する（`Remedy.split`）。子を持てば、もう leaf ではない（`Requestor.split_not_leaf`） |
| 詰め終わっていない | 詰める（`Remedy.refine`）。大きいと分かれば、分解する |
| Blocked で、前提を誰も提案していない | 前提の Issue を立てる（`Remedy.prerequisite`） |
| Blocked で、前提を別の Issue が提案している | 待つ。その Issue をキックする |
| 子を持つ | 子をキックする |

- どの手当ても、Issue の書き換えか、Issue を足すことで、実装や PR には手を入れない（`Repository.remedy`）。
- 「大きすぎる」の基準は、束ね方（[Issue](../Issue/issue.md)）による。

## 務め

- 務めを果たしている（`Requestor.Keeps`）：構造が健全で、引き受けなかった要件に行き先があり、済んだ親 Issue を振り返っていて、仕事が流れていて、取りかかれる Issue をどれもキックしている（`Requestor.kicked`）。
- 務めを取り戻す（`Requestor.Responds`）：リポジトリが一歩変わったら、手当てだけ（`Repository.remedyAll`）で、務めを果たしている状態に戻す。取りかかれる Issue がなくなれば、手当てで作り出す。

Requestor が直すのは Issue だけで、実装や子の PR には手を入れない（親の PR は出す）。状態（済んだか・Blocked か）は Issue の本文に書かず、リポジトリから導くので、直す対象は構造（子の分け方と、前提とする要件）だけになる。
