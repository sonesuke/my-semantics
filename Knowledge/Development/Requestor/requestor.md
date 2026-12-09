---
type: concept
title: Requestor
description: Issue の書き手で、なぜ（要求の価値）を持つ。プロジェクトマネージャーに手当てを求められたら Issue の構造を直し、取りかかれる仕事を作り出してキックし続ける。
tags: [development, requestor, issue]
sources:
  - resource: ./Model.lean
  - resource: ../Split/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-09T00:00:00Z" }
---

# Requestor

Requestor（`Requestor`）は、Issue の書き手。なぜ（要求の価値）を持ち、要件を書き、詰め、分解する。Issue の構造を確かめるのは[プロジェクトマネージャー](../ProjectManager/project-manager.md)で、Requestor は、手当てを求められたら Issue を直す。取りかかれる仕事をキックし続ける。

## Lean で読むもの

`Model.lean` に、次の順で置いている。

- 流れ：`Repository.Ready`・`Repository.Flowing`・`Repository.not_ready_cases`
- 手当てと務め：`Requestor.Remedy`・`Repository.remedy`・`Repository.remedyAll`・`Requestor.split_not_leaf`・`Requestor`・`Requestor.Keeps`・`Requestor.Responds`
- 割り直し：`Requestor.Resplits`・`Repository.resolved_with_issues`・`Repository.healthy_remedy_resplit`
- 割り直しで閉じるもの：`Issue.Descends`・`Repository.Detached`・`Repository.Wanted`・`Repository.splitUnclosed`・`Repository.Orphaned`・`Repository.close`・`Repository.splitUnclosed_eq`・`Repository.remedy_split_eq`・`Repository.mem_remedy_split_iff`・`Repository.openIssue_remedy_split_iff`・`Repository.wanted_iff_remedy_split`・`Repository.not_openIssue_remedy_split`・`Repository.mem_remedy_split_of_parent`

## 開発の役割

| 役割 | 書くもの | 読むもの | すること |
| --- | --- | --- | --- |
| Requestor | [Issue](../Issue/issue.md) | ― | なぜを持ち、要件を書き、手当てを求められたら構造を直し、仕事をキックする |
| [開発者](../Developer/developer.md) | PR | Issue | Issue に応えて PR を書く。ルールとソースを読む費用を払う |
| 承認者（[PR](../PullRequest/pull-request.md)） | ― | Issue・PR | PR を受け入れるかを、開発者たちに代わって判断する |
| [プロジェクトマネージャー](../ProjectManager/project-manager.md) | 設計ルールを導入する Issue | リポジトリ | リポジトリの決まりを一歩ごとに見張り、破れていれば受け持ちに手当てを求める。必要なルールを導入する |

- PR の書き手が開発者で、読者が承認者であるのと並んで、Issue の書き手が Requestor で、読者が実装する人と承認者である。承認者が要求の価値を判断するときの拠り所は、Requestor が書いたなぜである。

## 取りかかれないときの手当て

| 作業可能でない理由 | 手当て |
| --- | --- |
| 大きすぎる | 分解する（`Remedy.split`）。「大きすぎる」の基準は、束ね方（[Issue](../Issue/issue.md)）による |
| 詰め終わっていない | 詰める（`Remedy.refine`）。大きいと分かれば、分解する |
| Blocked で、前提を誰も提案していない | 前提の Issue を立てる（`Remedy.prerequisite`） |
| Blocked で、前提を別の Issue が提案している | 待つ。その Issue をキックする |
| 子を持つ | 子をキックする |

- 本文が Issue を表さない（区域を述べないなど）と手当てを求められたら、本文を書き直す（`Remedy.describe`）。分解した子や前提の Issue のように足した Issue の本文も、これで合わせる。書き換えや Issue を足すことは、本文を変えないためである。

## 割り直し

割り方が下手な親 Issue には、割り直す（`Requestor.Resplits`）。新しい手当ては作らず、分解の手当て（`Remedy.split`）を、すでに子を持ち、済んでいない親 Issue に当てる。子を書き換えた計画は、親の要件を保ち、健全で、済んだ子を残し、[割り方](../Split/split.md)の費用を大きくしない（`Task.Plan.Resplit`）。元の構造が健全で、足す子のうち親になるものが健全なら、割り直したあとも Issue の構造は健全である（`Repository.healthy_remedy_resplit`）。

割り直しで新しい子に残らなかった元の子（外れた子）と、その子孫は、木から外れる（`Repository.Detached`）。そのうち、もう誰も求めていないものは、分解の手当ての中で閉じる。閉じなければ、もう誰も求めていない仕事が、親のない開いた Issue として、引き受け手を待つ仕事と見分けがつかなくなる。

ただし、外れた子やその子孫が、別の開いた親 Issue の子でもあれば、その親はまだ子を求めているので閉じない。外れた親が別の親と共有されて残れば、その子孫も残る。

| 閉じたあとで言えること | 定理 |
| --- | --- |
| 木から外れた Issue が開いたまま残るのは、開いた Issue の子であるときだけ | `Repository.not_openIssue_remedy_split` |
| 開いた Issue の子は、外れていても閉じない | `Repository.mem_remedy_split_of_parent` |

何を閉じるかは、閉じる前のリポジトリで、外れていない開いた Issue から子をたどって届くか（`Repository.Wanted`）で決める。閉じたあとのリポジトリで「どの開いた Issue の子でもない」と決めようとすると、子を閉じるかが親を閉じるかによって、決め方が循環するためである。閉じたあとで読んでも同じになるので（`Repository.wanted_iff_remedy_split`）、上の二つは閉じたあとの言葉で言える。

| 閉じ方の案 | 取らない・取る理由 |
| --- | --- |
| どの Issue でも閉じる手当てを足す | 取らない。開いている Issue をすべて閉じれば、仕事が流れている（`Repository.Flowing`）が空に成り立ち、務めがただで果たせてしまう |
| 分解の手当ての中で、子から外したものとその子孫だけ閉じる | 取る。閉じられるのは、Requestor が子から外した Issue と、それに連なる Issue に限られる |

リポジトリは Issue の状態を持たないので、閉じることは、リポジトリの Issue から外すこと（`Repository.close`）になる。解決は Issue の並びによらないので、すでに解決された元の子は、解決されたまま残る（`Repository.resolved_with_issues`）。

## 扱わないこと

- 誰が Issue を書き換えてよいかの権限と統制は、扱わない。
- Requestor が直すのは Issue だけで、実装や子の PR には手を入れない（親の PR は出す）。状態（済んだか・Blocked か）は Issue の本文に書かず、リポジトリから導くので、直す対象は構造（子の分け方と、前提とする要件）だけになる。
