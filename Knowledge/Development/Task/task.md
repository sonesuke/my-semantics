---
type: concept
title: Task
description: 一つの PR が受け持つ作業の単位。要求が何をなぜ求めるかを定め、Task は前提と区域を持つ。構造化 Issue は Task の計画を伝える。
tags: [development, task, dependency]
sources:
  - resource: ./Model.lean
generated: { by: "openai/codex", at: "2026-12-06T00:00:00Z" }
---

# Task

なぜ注文を取り消せるようにしたいかは、要求に書く。取り消しの作業をいつ始められるかは、その Task の前提を見る。「注文を登録できること」がまだ取り込まれていなければ、取り消しの作業は待つ。送料の見積もりがその前提を持たなければ、先に始めてもよい。

[構造化 Issue](../Issue/issue.md) を読むときは、まず親と子の要件で、困りごとをどう分けたかを見る。次に Task の前提で、どの作業から始められるかを見る。親の [PR](../PullRequest/pull-request.md) では、子の成果を集めた上で、親の要求を満たしたかを確かめる。

## Lean で読むもの

- 作業の単位と計画：`Task`・`Task.Kind`・`Task.Plan`・`Task.changeRequest`・`Task.Refactoring`・`Issue.taskPlan`
- 作業の形と順番：`Task.Bundled`・`Task.GoodForm`・`Task.FormJustified`・`Task.formJustified_of_goodForm`・`Task.Precedes`
- 状態：`Task.BlockedAt`・`Task.DoneAt`・`Task.doneAt_iff_of_refactoring`
- 計画の健全さ：`Task.Plan.Covered`・`Task.Plan.StartableAt`・`Task.Plan.Acyclic`・`Task.Plan.PrerequisitesClosed`・`Task.Plan.ProgressingAt`・`Task.Plan.progressingAt_of_acyclic`・`Task.Plan.HealthyAt`・`Task.Plan.HealthyAt.exists_startable`

## 作業の分け方

縦に分けるか、横に分けるかの例：

| | 横に分ける | 縦に分ける |
| --- | --- | --- |
| 例 | backend だけの Issue と、frontend だけの Issue | backend と、それを使う frontend を一つの Issue に |
| 要件の言葉 | 内部の振る舞いになりがち | 要求の言葉で書ける |
| 実動作確認 | 使う人の立場では確かめられない | e2e で確かめられる |
| なぜとのつながり | 困りごとがどう解消するかが見えない | 満たせば困りごとの一部が解消する |
| 承認 | 承認しても、要件が満たされたかは分からない | 承認の時点で判断できる |

- 縦に分けると、変更は層をまたいで散らばる。ただ、要件に対しては、変更は一つの PR に固まっている。

束ねる単位の目安：

| 条件 | PR を作る人にとって | 承認する人にとって |
| --- | --- | --- |
| 変更が固まっている | 一度に作れる | 変更の表が短い |
| 実動作確認がしやすい | 一通りの確認で分かる | 検証の表が短い |

外れてよい理由の例（どれも、[開発者](../Developer/developer.md)たちがルールとソースを読む費用を下げる）：

| 外れ方 | 読む費用をどう下げるか |
| --- | --- |
| 設計ルールの変更 | ルールを覚える費用と、ソースを読む費用の釣り合いを変える |
| 共通の土台を先に作る | 同じ仕組みを機能ごとに作らずに済み、読むソースが減る |

- こうした Task の要件は、使う人から見た振る舞いを持たず、「ルールに適合する」といった命題になる。実動作での検証は、ビルドや CI になる。
- どの読む費用がどう下がるかを作業の理由として示すと、承認者は、既定の形から外れてよいかを判断できる。
