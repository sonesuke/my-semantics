---
type: concept
title: Task
description: 一つの PR が受け持つ作業の単位。変更要件・前提・作業領域を持ち、計画（Task の木）とその割り方を定める。
tags: [development, task, dependency]
sources:
  - resource: ./Model.lean
  - resource: ./Plan.lean
  - resource: ./ChangeRequest.lean
  - resource: ./WorkArea.lean
  - resource: ./SplitCost.lean
  - resource: ./SplitRisk.lean
  - resource: ./SplitPriority.lean
  - resource: ./SplitRefactoring.lean
  - resource: ./Resplit.lean
  - resource: ./Reconsider.lean
  - resource: ../Developer/Model.lean
  - resource: ../PullRequest/Model.lean
  - resource: ../../InformationArchitecture/Map/Zone.lean
  - resource: ../Behavior/Model.lean
  - resource: ../Issue/Model.lean
  - resource: ../Artifact/Diff.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# Task

Task は、一つの PR が受け持つ作業の単位である。[構造化 Issue](../Issue/issue.md) は Task の計画を伝え、[PR](../PullRequest/pull-request.md) はその作業を引き受ける。

## タスクをどう割るか

1. **一つの PR にどこまで束ねるか。** 変更タスクの切り目を決めるときは `Task.GoodForm` を読む。
2. **その分け方で親の仕事を進められるか。** 子を並べて計画全体を点検するときは `Task.Plan.HealthyAt` に進む。
3. **二つの分割案からどちらを選ぶか。** どちらも健全なら、案を比べる基準は `Task.Plan.SplitNoWorse` にある。

子 PR を進める途中で計画を見直すときは、見直しのきっかけを `PullRequest.Unforeseen` で、割り直した案に求める条件を `Task.Plan.Resplit` で読む。

## 木の外を待つ子

親の健全さを調べるときは、済んでいない子のうち、内部の前提がそろった子があるかを見る（`Task.Plan.ProgressingAt`）。前提の要件が足りない子や、取り込まれていないリファクタリングを待つ子は、外にも待つ相手がいても、内部の前提がそろったことにはならない。

着手するときは、さらに、木の外で待つ根（`externalRoots`）がすべて済んだかを確かめる。未完で詰め終わった leaf は、内部の前提がそろい、外の根が済めば仕掛り可能になる（`Task.Plan.startableAt_of_externalDone`）。木をまたぐ循環は[プロジェクトマネージャー](../ProjectManager/project-manager.md)が見張る。

## Lean で読むもの

- `Model.lean`：`Task`・`Task.Kind`・`Task.changeRequest`・`Task.Refactoring`・`Task.Bundled`・`Task.GoodForm`・`Task.Precedes`・`Task.BlockedAt`・`Task.DoneAt`・`Task.exposedChanges`・`Task.outerReach`
- `Plan.lean`：`Task.Plan`・`Task.Plan.Precedes`・`Task.Plan.InternallyBlockedAt`・`Task.Plan.ExternalDone`・`Task.Plan.BlockedAt`・`Task.Plan.Covered`・`Task.Plan.StartableAt`・`Task.Plan.Acyclic`・`Task.Plan.PrerequisitesClosed`・`Task.Plan.ProgressingAt`・`Task.Plan.HealthyAt`
- `ChangeRequest.lean`：`Task.ChangeRequest`・`Task.ChangeRequest.atoms`・`Task.ChangeRequest.Refined`・`Task.ChangeRequest.RequestWorded`・`Task.ChangeRequest.apply`・`Task.ChangeRequest.applySpec`・`Task.ChangeRequest.ChangesRules`・`Task.ChangeRequest.keep`
- `WorkArea.lean`：`Artifact.zonePlaces`・`Artifact.zoneSources`・`Artifact.outsideSources`・`Artifact.SameOutside`
- `SplitCost.lean`：`Evidence.Covers`・`Task.addedBehaviors`・`Task.checkCost`・`Task.exposedCheckCost`・`Task.ForcedOutOfWorkArea`・`Task.Plan.OverrunExpected`・`Task.OffForm`・`Task.Plan.overrunCost`・`Task.Plan.deviationCost`・`Task.Plan.Ordered`・`Task.Plan.Parallel`・`Task.Plan.Conflicts`・`Task.Plan.conflictCount`・`Task.Plan.conflictCost`・`Task.Plan.refactoringCost`・`Task.Plan.childCost`・`Task.Plan.splitCost`
- `SplitRisk.lean`：`Task.Plan.outerReach`・`Task.Plan.waiters`・`Task.Plan.waiterCount`・`Task.Plan.innerReach`・`Environment`・`Environment.development`・`Environment.production`・`Task.Plan.directOuterReach`・`Task.Plan.WaitsNecessary`
- `SplitPriority.lean`：`Task.Plan.SplitNoWorse`・`Task.Plan.SplitRival`・`Task.Plan.leastOuterReach`・`Task.Plan.OuterLeast`・`Task.Plan.leastInnerReach`・`Task.Plan.InnerLeast`・`Task.Plan.leastSplitCost`・`Task.Plan.outerExcess`・`Task.Plan.innerExcess`・`Task.Plan.splitEntropy`
- `SplitRefactoring.lean`：`Task.Plan.waitOn`・`Task.Plan.refactorFirst`・`Task.Plan.RefactoringPlanned`
- `Reconsider.lean`：`PullRequest.undertaken`・`PullRequest.checkedCost`・`PullRequest.Unforeseen`
- `Resplit.lean`：`Task.Plan.Resplit`・`Task.Plan.after`・`Task.Plan.replace`
- [Issue](../Issue/issue.md)の `Model.lean`：`Issue.taskPlan`
- [開発者](../Developer/developer.md)の `Model.lean`：`Developer`
- [振る舞い](../Behavior/behavior.md)の `Model.lean`：`Behavior.Exposed`
- [成果物](../Artifact/artifact.md)の `Diff.lean`：`Artifact.Files`・`Artifact.Diff`・`Behavior.Change`・`Behavior.changes`
