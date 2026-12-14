---
type: concept
title: ユースケース
description: 主体が目的を達成するための使い方を表す。振る舞いを名前で指して順に当て、終わりの状態に着く。振る舞いは、ユースケースから洗い出す。
tags: [development, use-case, behavior]
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
  - resource: ../Persona/Model.lean
  - resource: ../Artifact/Model.lean
  - resource: ../Observation/Model.lean
generated: { by: "openai/gpt-6.3-astra", at: "2026-12-14T14:38:00Z" }
---

# ユースケース

## 同じ目的の使い方を比べるには

経理担当者が入金を照合するために、会計システムに明細の取得を頼む場合と、自分で明細を入力する場合を比べる。
最後の操作を誰が担っても、比較する二つの使い方は `UseCase.subject` と `UseCase.goal` で探せる。
未入金の督促のように、まだ使い方のない目的も探すなら、[アクター](../Actor/actor.md)の目的からたどる。

## 使い方を記述してから実装で確かめるまで

1. **誰がどの順に操作するか。** 一連の使い方を書くときは `UseCase`、個々の操作を書くときは `UseCase.Step` を読む。人と外部システムが操作を分担する例は[ペルソナ](../Persona/persona.md)で読む。
2. **その手順で期待する状態に着けるか。** 仕様に書いた手順と操作が噛み合うかを調べるなら、[振る舞い](../Behavior/behavior.md)の `UseCase.Coherent` に進む。
3. **実装を動かしても期待どおりか。** 同じシナリオを実装に照らすときは、[観測](../Observation/observation.md)の `UseCase.RealizedBy` を読む。

## Lean で読むもの

- `Model.lean`：`Level`・`Factor`・`Factor.Fits`・`Factor.Case`・`UseCase.Step`・`UseCase`・`UseCase.actors`
- `Genre.lean`：`UseCase.Reader.Question.scenario`・`UseCase.Move.scenario`・`UseCase.genre`
- [振る舞い](../Behavior/behavior.md)の `Enrich.lean`：`Factor.Enriches`・`UseCase.Coherent`
- [観測](../Observation/observation.md)の `Model.lean`：`Behavior.Step.observe`・`UseCase.RealizedBy`
- [成果物](../Artifact/artifact.md)の `Spec.lean`：`Artifact.Spec.StateOn`・`Artifact.Spec.OneState`・`Artifact.Spec.UseCasesEnriched`・`Artifact.Spec.UseCasesBehave`・`Artifact.Spec.BehaviorsUsed`・`Artifact.Spec.UseCasesCoherent`
