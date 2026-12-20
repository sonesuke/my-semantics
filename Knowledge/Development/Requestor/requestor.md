---
type: concept
title: Requestor
description: Issue の書き手で、なぜ（要求の価値）を持つ。プロジェクトマネージャーに手当てを求められたら Issue の構造を直し、取りかかれる仕事を作り出してキックし続ける。
tags:
  - development
  - requestor
  - issue
sources:
  - resource: ./Model.lean
  - resource: ../Task/Resplit.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-10T00:00:00Z"
---

# Requestor

Requestor（`Requestor`）は、Issue の書き手。なぜ（要求の価値）を持ち、要件を書き、詰め、分解する。Issue の構造を確かめるのは[プロジェクトマネージャー](../ProjectManager/project-manager.md)で、Requestor は、手当てを求められたら Issue を直す。取りかかれる仕事をキックし続ける。

## 開発の役割

| 役割                                                             | 書くもの                   | 読むもの   | すること                                                                                           |
| ---------------------------------------------------------------- | -------------------------- | ---------- | -------------------------------------------------------------------------------------------------- |
| Requestor                                                        | [Issue](../Issue/issue.md) | ―          | なぜを持ち、要件を書き、手当てを求められたら構造を直し、仕事をキックする                           |
| [開発者](../Developer/developer.md)                              | PR                         | Issue      | Issue に応えて PR を書く。ルールとソースを読む費用を払う                                           |
| 承認者（[PR](../PullRequest/pull-request.md)）                   | ―                          | Issue・PR  | PR を受け入れるかを、開発者たちに代わって判断する                                                  |
| [プロジェクトマネージャー](../ProjectManager/project-manager.md) | 設計ルールを導入する Issue | リポジトリ | リポジトリの決まりを一歩ごとに見張り、破れていれば受け持ちに手当てを求める。必要なルールを導入する |

- PR の書き手が開発者で、読者が承認者であるのと並んで、Issue の書き手が Requestor で、読者が実装する人と承認者である。承認者が要求の価値を判断するときの拠り所は、Requestor が書いたなぜである。

## 取りかかれないときの手当て

| 作業可能でない理由                          | 手当て                                                                                         |
| ------------------------------------------- | ---------------------------------------------------------------------------------------------- |
| 大きすぎる                                  | 分解する（`Remedy.split`）。「大きすぎる」の基準は、束ね方（[Issue](../Issue/issue.md)）による |
| 詰め終わっていない                          | 詰める（`Remedy.refine`）。大きいと分かれば、分解する                                          |
| Blocked で、前提を誰も提案していない        | 前提の Issue を立てる（`Remedy.prerequisite`）                                                 |
| Blocked で、前提を別の Issue が提案している | 待つ。その Issue をキックする                                                                  |
| 子を持つ                                    | 子をキックする                                                                                 |

- 本文が Issue を表さない（作業領域を述べないなど）と手当てを求められたら、本文を書き直す（`Remedy.describe`）。分解した子や前提の Issue のように足した Issue の本文も、これで合わせる。書き換えや Issue を足すことは、本文を変えないためである。

## 割り直し

割り方が下手な親 Issue には、割り直す（`Requestor.Resplits`）。新しい手当ては作らず、分解の手当て（`Remedy.split`）を、すでに子を持ち、済んでいない親 Issue に当てる。子を書き換えた計画は、親の要件を保ち、健全で、済んだ子を残し、[割り方](../Task/task.md)を、取り返しのつかなさ、人が払う費用の順に比べて悪くしない（`Task.Plan.Resplit`）。元の構造が健全で、足す子のうち親になるものが健全なら、割り直したあとも Issue の構造は健全である（`Repository.healthy_remedy_resplit`）。

割り直しで新しい子に残らなかった元の子（外れた子）と、その子孫は、木から外れる（`Repository.Detached`）。そのうち、もう誰も求めていないものは、分解の手当ての中で閉じる。閉じなければ、もう誰も求めていない仕事が、親のない開いた Issue として、引き受け手を待つ仕事と見分けがつかなくなる。

ただし、外れた子やその子孫が、別の開いた親 Issue の子でもあれば、その親はまだ子を求めているので閉じない。外れた親が別の親と共有されて残れば、その子孫も残る。

| 閉じたあとで言えること                                                   | 定理                                    |
| ------------------------------------------------------------------------ | --------------------------------------- |
| 木から外れた Issue が開いたまま残るのは、開いた Issue の子であるときだけ | `Repository.not_openIssue_remedy_split` |
| 開いた Issue の子は、外れていても閉じない                                | `Repository.mem_remedy_split_of_parent` |

何を閉じるかは、閉じる前のリポジトリで、外れていない開いた Issue から子をたどって届くか（`Repository.Wanted`）で決める。閉じたあとのリポジトリで「どの開いた Issue の子でもない」と決めようとすると、子を閉じるかが親を閉じるかによって、決め方が循環するためである。閉じたあとで読んでも同じになるので（`Repository.wanted_iff_remedy_split`）、上の二つは閉じたあとの言葉で言える。

| 閉じ方の案                                               | 取らない・取る理由                                                                                                              |
| -------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------- |
| どの Issue でも閉じる手当てを足す                        | 取らない。開いている Issue をすべて閉じれば、仕事が流れている（`Repository.Flowing`）が空に成り立ち、務めがただで果たせてしまう |
| 分解の手当ての中で、子から外したものとその子孫だけ閉じる | 取る。閉じられるのは、Requestor が子から外した Issue と、それに連なる Issue に限られる                                          |

リポジトリは Issue の状態を持たないので、閉じることは、リポジトリの Issue から外すこと（`Repository.close`）になる。解決は Issue の並びによらないので、すでに解決された元の子は、解決されたまま残る（`Repository.resolved_with_issues`）。

## 作業領域が重なる Issue を待たせる

作業領域が重なり、どちらももう一方を待たない開いた leaf の Issue の組があると、[プロジェクトマネージャー](../ProjectManager/project-manager.md)に手当てを求められる（`Repository.OverlapOrdered`）。一方を待たせるときは、次のように書き換える。

| 組         | 手当て                                                                         | 健全さ                              | 循環                                                                  |
| ---------- | ------------------------------------------------------------------------------ | ----------------------------------- | --------------------------------------------------------------------- |
| 同じ親の中 | 親を分解し直し、子 `q` を、子 `p` の後に来るものに置き換える（`Remedy.split`） | `Repository.healthy_remedy_replace` | `Task.Plan.acyclic_replace_after`・`Task.Plan.acyclic_replace_waitOn` |
| 木が違う   | leaf `q` に、`p` の木の根 `R` を待たせる（`Remedy.defer`）                     | `Repository.healthy_defer`          | `Repository.waitsAcyclic_defer`                                       |

- 木が違うときは、親の計画に含まれる `q` も一緒に書き換える。相手の根が変わらず、外部待ちを除いても両方の根が互いに異なり、どの子とも区別できれば、書き換えた組は決まりを満たす（`Repository.waitsFor_defer`）。
- リファクタリングのマージ記録は計画そのもので引くので、その計画は保つ（`Repository.PreservesRefactorings`）。対象の leaf `q` 自身がリファクタリングなら、待ちを足すとその計画が変わるため、`healthy_defer` と `waitsAcyclic_defer` は適用できない。
- 循環を防ぐには、外部待ちを除いた計画（`Task.Plan.waitKey`）で `R` と `q` が異なり、`q` から `R` へ順番をたどれないことを確かめる。足すのは `R` から `q` への一辺だけである。木をまたぐ衝突は一つの親の割り方の費用には含めない。
- 同じ親の中では、`p` が提案する要件を `q` の前提に足す（`Task.Plan.after`）。`p` がリファクタリングなら、要件を提案しないので、`q` に `p` を待たせる（`Task.Plan.waitOn`）。要件を提案しない変更の子は、どちらの形でも待てないので扱わない。
- 同じ親の中の手当ては、決まりを取り戻す分解の手当てで、同じ親の健全な割り方に書き換え、済んだ子を残し、[割り方](../Task/task.md)の費用が真に下がる（`Requestor.splits_replace_after`）。費用は自然数なので、くり返せば、いつか止まる。待たせた子は先の子の上に積まれるので、中の巻き込みは増えうる。条件の段の決まりを取り戻す手当ては、程度で比べる割り直し（`Task.Plan.Resplit`）より先に立つので、割り直しではなく、取り返しのつかなさを増やさない規則には縛られない。
- 示すのは、組一つの手当てである。決まり全体が満たされるまでの手当ての並びは示さない。
- 子を持つ Issue の割り直しは、その祖先の Issue を書き換えない（`Repository.remedy`）。今のふるまいのまま使う。

## 扱わないこと

- 誰が Issue を書き換えてよいかの権限と統制は、扱わない。
- Requestor が直すのは Issue だけで、実装や子の PR には手を入れない（親の PR は出す）。状態（済んだか・Blocked か）は Issue の本文に書かず、リポジトリから導くので、直す対象は構造（子の分け方と、前提とする要件）だけになる。

## Lean で読むもの

- `Model.lean`：`Repository.Ready`・`Repository.Flowing`・`Task.Plan.deferTo`・`Issue.deferTo`・`Repository.PreservesRefactorings`・`Requestor.Remedy`・`Repository.remedy`・`Repository.remedyAll`・`Requestor`・`Requestor.Keeps`・`Requestor.Responds`・`Requestor.Resplits`・`Repository.Detached`・`Repository.Wanted`・`Repository.splitUnclosed`・`Repository.Orphaned`・`Repository.close`・`Repository.RootsAcyclic`・`Issue.after`
