---
type: concept
title: 振る舞い
description: 振る舞いは操作で、状態と引数をとり、操作のあとの状態を返す。照合・ユースケース・割り方への道を案内する。
tags: [development, behavior, verification]
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
  - resource: ./Enrich.lean
  - resource: ../UseCase/Model.lean
  - resource: ../Observation/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# 振る舞い

期待される振る舞い（`Behavior`）は仕様の側に、観測される振る舞いは実装全体の側にある。定義と理由は `Model.lean` の docstring が正本で、ここには、ほかのフォルダへの道だけを書く。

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

## まだ決めていないこと

- 外から見えるかを、人の判定ではなく、ユースケース（e2e で観測する高さ）に現れるかで決めるか。
