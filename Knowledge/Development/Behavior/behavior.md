---
type: concept
title: 振る舞い
description: 振る舞いは操作で、状態と引数をとり、操作のあとの状態を返す。照合・ユースケース・割り方への道を案内する。
tags:
  - development
  - behavior
  - verification
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
  - resource: ./Enrich.lean
  - resource: ../UseCase/Model.lean
  - resource: ../Observation/Model.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-13T00:00:00Z"
---

# 振る舞い

## 操作について何を確かめたいか

- **いつ操作でき、何が起こるはずか。** 仕様を読む入口は `Behavior.Guard` と `Behavior.Expected`。前後の操作も含めて追うときは、[ユースケース](../UseCase/use-case.md)から読む。
- **手元の入力で期待どおりに動いたか。** 一つの状態と引数での照合は[検証](../Verification/verification.md)の `Behavior.Matches`、振る舞い全体の実現は[観測](../Observation/observation.md)の `Behavior.RealizedBy` を読む。
- **操作の変更はどこまで外に見えるか。** [成果物](../Artifact/artifact.md)の `Behavior.changes` で変更前後を比べ、[Task](../Task/task.md)の `Task.outerReach` で外の巻き込みを見積もる。

## まだ決めていないこと

- 外から見えるかを、人の判定ではなく、ユースケース（e2e で観測する高さ）に現れるかで決めるか。

## Lean で読むもの

- `Model.lean`：`Behavior.Guard`・`Behavior.Guard.Case`・`Behavior.Expected`・`Behavior`・`Behavior.Exposed`・`Behavior.SameState`
- `Genre.lean`：`Behavior.Reader.Question.factors`・`Behavior.Reader.Question.guard`・`Behavior.Reader.Question.expected`・`Behavior.Move.factors`・`Behavior.Move.guard`・`Behavior.Move.expected`・`Behavior.genre`
- `Enrich.lean`：`Factor.Case.Agrees`・`Factor.Enriches`・`Behavior.On`・`Behavior.On.guard`・`Behavior.On.expected`・`Behavior.Step`・`Behavior.Leads`・`UseCase.Step.ConcretizedBy`・`UseCase.Step.RunBy`・`UseCase.Run`・`UseCase.Coherent`・`UseCase.Behaves`・`Behavior.UsedBy`
- [ユースケース](../UseCase/use-case.md)の `Model.lean`：`Level`・`Factor`・`Factor.Case`・`UseCase`
- [要件](../Requirement/requirement.md)の `Genre.lean`：`Requirement.Move.requirements`
- [成果物](../Artifact/artifact.md)の `Diff.lean`：`Behavior.Change`・`Behavior.changes`
- [Task](../Task/task.md)の `Model.lean`：`Task.outerReach`
- [観測](../Observation/observation.md)の `Model.lean`：`Implementation.observe`・`Behavior.RealizedBy`
- [検証](../Verification/verification.md)の `Model.lean`：`Factor.cases`・`Behavior.cases`・`Behavior.Matches`
