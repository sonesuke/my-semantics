---
type: concept
title: Project Manager
description: Issue の構造を健全に保ち、仕掛り可能な仕事をキックし続ける役割。PR のマージや Issue の書き換えのたびに確かめ、崩れていれば Issue を書き換えて直す。子を持つ Issue は、親の PR で振り返ってから閉じる。
tags: [development, project-manager, issue]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-29T00:00:00Z" }
---

# Project Manager

Project Manager（`ProjectManager`）は、Issue の構造を健全に保ち、仕掛り可能な仕事をキックし続ける役割。

## 開発の役割

| 役割 | 相手にするもの | すること |
| --- | --- | --- |
| [開発者](../Developer/developer.md) | ルールと実装 | PR を書く。ルールと実装を読む費用を払う |
| 承認者（[PR](../PullRequest/pull-request.md)） | PR | PR を受け入れるかを、開発者たちに代わって判断する |
| Project Manager | Issue の構造 | 構造を健全に保ち、取りかかれる仕事をキックする |

- 良い親 Issue（[Issue](../Issue/issue.md)）は、一度満たせば終わりではない。PR のマージや Issue の書き換えで崩れ得るので、それを保つ役割がいる。
- 誰が Issue を書き換えてよいかの権限と統制は、扱わない。

## 確かめる時点

リポジトリが変わる一歩（`Repository.Step`）が、確かめる時点になる。

| 一歩 | 崩れ得るもの |
| --- | --- |
| PR のマージ（`Repository.Step.merge`） | 済んだ子・Blocked が外れた子が変わる。範囲を変えた PR なら、引き受けなかった要件の行き先がなくなる |
| Issue の書き換え（`Repository.Step.rewrite`） | 子が親を覆うか、子の順番 |

## 確かめること

| 確かめること | 中身 |
| --- | --- |
| 健全（`Repository.Healthy`） | 済んでいない親 Issue は、どれも今の成果物で良い親 Issue である |
| 行き先がある（`Repository.Rehomed`） | 範囲を変えてマージされた PR の、引き受けなかった要件（`PullRequest.uncoveredAtoms`）のうち親の要件であるものは、開いている子が引き受けている |
| 振り返った（`Repository.Retrospected`） | main で済んだ親 Issue のブランチには、どれも親の PR（[PR](../PullRequest/pull-request.md)）がある |
| 取りかかれる（`Repository.Ready`） | 開いていて、仕掛り可能（`Issue.StartableAt`）で、応える PR がまだ開いていない |

- 行き先を作るには、引き受けなかった要件を別の子に移すか、親から外す。親の要件でなくなれば、行き先は要らない。
- 子を持つ Issue は、親の PR なしには閉じない。親の PR は、子と承認された PR の表と、取りこぼしの行き先を持ち、文書に振り返りの節を持つ。Project Manager は、親の PR を出して振り返る。
- 範囲を変えていない PR には、引き受けなかった要件がないので、行き先は要らない（`Repository.rehomed_of_not_rescoped`）。

## 務め

- 務めを果たしている（`ProjectManager.Keeps`）：構造が健全で、引き受けなかった要件に行き先があり、済んだ親 Issue を振り返っていて、取りかかれる Issue をどれもキックしている（`ProjectManager.kicked`）。
- 務めを取り戻す（`ProjectManager.Responds`）：リポジトリが一歩変わったら、Issue の書き換えだけ（`Repository.rewriteAll`）で、務めを果たしている状態に戻す。

Project Manager が直すのは Issue だけで、実装や子の PR には手を入れない（親の PR は出す）。状態（済んだか・Blocked か）は Issue の本文に書かず、リポジトリから導くので、直す対象は構造（子の分け方と、前提とする要件）だけになる。
