---
type: concept
title: 振る舞い
description: 振る舞いは操作で、状態と引数をとり、操作のあとの状態を返す。照合・ユースケース・割り方への道を案内する。
tags: [development, behavior, verification]
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
  - resource: ../Observation/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# 振る舞い

期待される振る舞い（`Behavior`）は仕様の側に、観測される振る舞いは実装全体の側にある。定義と理由は `Model.lean` の docstring が正本で、ここには、ほかのフォルダへの道だけを書く。

## Lean で読むもの

- `Model.lean`：`Level`・`Factor`・`Factor.Fits`・`Factor.Case`・`Behavior.Guard`・`Behavior.Guard.Case`・`Behavior.Expected`・`Behavior`・`Behavior.Exposed`
- `Genre.lean`：`Behavior.Reader.Question.factors`・`Behavior.Reader.Question.guard`・`Behavior.Reader.Question.expected`・`Behavior.Move.factors`・`Behavior.Move.guard`・`Behavior.Move.expected`・`Behavior.genre`
- [要件](../Requirement/requirement.md)の `Genre.lean`：`Requirement.Move.requirements`
- [変更要件](../ChangeRequest/change-request.md)の `Model.lean`：`Behavior.Change`・`Behavior.changes`
- [Task](../Task/task.md)の `Model.lean`：`Task.outerReach`
- [観測](../Observation/observation.md)の `Model.lean`：`Implementation.observe`・`Behavior.RealizedBy`
- [検証](../Verification/verification.md)の `Model.lean`：`Factor.cases`・`Behavior.cases`・`Behavior.Matches`
- [ユースケース](../UseCase/use-case.md)の `Model.lean`：`UseCase`
- [ユースケース](../UseCase/use-case.md)の `Enrich.lean`：`Factor.Enriches`・`Behavior.On`・`Behavior.Leads`・`UseCase.Coherent`

## まだ決めていないこと

- 外から見えるかを、人の判定ではなく、ユースケース（e2e で観測する高さ）に現れるかで決めるか。
