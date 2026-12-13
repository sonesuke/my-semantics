---
type: concept
title: ユースケース
description: 使い方を表す。要求の目的を実現し、振る舞いを順に当てて終わりの状態に着く。
tags: [development, use-case, behavior]
sources:
  - resource: ./Model.lean
  - resource: ./Enrich.lean
  - resource: ./Genre.lean
  - resource: ../Actor/Model.lean
  - resource: ../Artifact/Model.lean
  - resource: ../Observation/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# ユースケース

[要求](../Need/need.md)の目的は、ユースケースで実現される。ユースケースは[振る舞い](../Behavior/behavior.md)の列を当て、実現は[観測](../Observation/observation.md)との照合で決まる。

## Lean で読むもの

- `Model.lean`：`UseCase.Step`・`UseCase`
- `Enrich.lean`：`Factor.Case.Agrees`・`Factor.Enriches`・`Behavior.On`・`Behavior.On.guard`・`Behavior.On.expected`・`Behavior.Step`・`Behavior.Leads`・`UseCase.Step.ConcretizedBy`・`UseCase.Step.RunBy`・`UseCase.Run`・`UseCase.Coherent`
- `Genre.lean`：`UseCase.Reader.Question.act`・`UseCase.Reader.Question.scenario`・`UseCase.Reader.Question.done`・`UseCase.Move.useCase`・`UseCase.Move.scenario`・`UseCase.Move.requirements`・`UseCase.genre`
- [観測](../Observation/observation.md)の `Model.lean`：`Behavior.Step.observe`・`UseCase.RealizedBy`
- [成果物](../Artifact/artifact.md)の `Model.lean`：`Artifact.StateOn`・`Artifact.OneState`・`Artifact.UseCasesEnriched`・`Artifact.UseCasesBehave`・`Artifact.UseCasesCoherent`
