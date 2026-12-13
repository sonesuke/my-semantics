---
type: concept
title: ユースケース
description: 使い方を表す。振る舞いを名前で指して順に当て、終わりの状態に着く。振る舞いは、ユースケースから洗い出す。
tags: [development, use-case, behavior]
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
  - resource: ../Actor/Model.lean
  - resource: ../Artifact/Model.lean
  - resource: ../Observation/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# ユースケース

ユースケースは[振る舞い](../Behavior/behavior.md)の列を当て、実現は[観測](../Observation/observation.md)との照合で決まる。

## Lean で読むもの

- `Model.lean`：`Level`・`Factor`・`Factor.Fits`・`Factor.Case`・`UseCase.Step`・`UseCase`・`UseCase.words`・`UseCase.actors`
- `Genre.lean`：`UseCase.Reader.Question.scenario`・`UseCase.Move.scenario`・`UseCase.genre`
- [振る舞い](../Behavior/behavior.md)の `Enrich.lean`：`Factor.Enriches`・`UseCase.Coherent`
- [観測](../Observation/observation.md)の `Model.lean`：`Behavior.Step.observe`・`UseCase.RealizedBy`
- [成果物](../Artifact/artifact.md)の `Spec.lean`：`Artifact.Spec.StateOn`・`Artifact.Spec.OneState`・`Artifact.Spec.UseCasesEnriched`・`Artifact.Spec.UseCasesBehave`・`Artifact.Spec.BehaviorsUsed`・`Artifact.Spec.UseCasesCoherent`
