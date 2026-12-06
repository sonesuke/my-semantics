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
- 束ね方と順番：`Task.Bundled`・`Task.Precedes`
- 状態：`Task.BlockedAt`・`Task.DoneAt`・`Task.doneAt_iff_of_refactoring`
