---
type: concept
title: ルール
description: ソースコードか運用オペレーションが守るべき決まり。設計ルールと運用ルールがある。
tags: [development, rule]
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# ルール

「秘密情報をソースに書かない」は設計ルールで、「main への直接の push を禁じる」は運用ルールである。どちらも、[制約](../Constraint/constraint.md)「ISMS を満たす」から来た[要件](../Requirement/requirement.md)を出どころに持つ。「関数の入出力は、必ず Unit test を書く」は、出どころを持たず、判断だけで立つ。

## Lean で読むもの

- `Model.lean`：`Rule.Operation`・`Rule.Body`・`Rule`・`Rule.Kind`・`Rule.kind`・`Rule.ConformedBy`・`Source.exemption`・`Rule.Grounded`・`Constraint.RuledBy`
- `Genre.lean`：`Rule.Reader.Question.rule`・`Rule.Reader.Question.ruleBasis`・`Rule.Reader.Question.judgment`・`Rule.Move.rule`・`Rule.Move.ruleBasis`・`Rule.Move.judgment`・`Rule.genre`
- [成果物](../Artifact/artifact.md)の `Spec.lean`：`Artifact.Spec.RulesGrounded`・`Artifact.Spec.ConstraintsRuled`
- [成果物](../Artifact/artifact.md)の `Model.lean`：`Rule.ExpressedIn`・`Artifact.OperationsExpressed`
- [成果物](../Artifact/artifact.md)の `Correctness.lean`：`Artifact.Conforms`
- [適合の検査](../Conformance/conformance.md)の `Model.lean`：`Artifact.designRules`・`ConformanceCheck`
- [開発者](../Developer/developer.md)の `Model.lean`：`Developer`
