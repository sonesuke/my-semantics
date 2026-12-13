---
type: concept
title: 正しさと適合
description: 成果物が正しいか（要件が成り立ち、振る舞いが実現される）、設計ルールに適合するか、要求が実現されているか。
tags: [development, correctness]
sources:
  - resource: ./Model.lean
  - resource: ../Artifact/Model.lean
  - resource: ../Observation/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# 正しさと適合

正しさは仕様（[要件](../Requirement/requirement.md)と[期待される振る舞い](../Behavior/behavior.md)）に照らして、適合は[設計ルール](../Rule/rule.md)に照らして、[成果物](../Artifact/artifact.md)を見れば決まる。振る舞いの実現は[観測](../Observation/observation.md)との照合で決まり、それを畳み込むと[要求](../Need/need.md)の実現の根拠になる。

## Lean で読むもの

- 要求の実現：`Need.UseCaseRealizedIn`・`Constraint.SatisfiedBy`・`Need.Realized`・`Need.not_realized_of_violates`・`Need.Realized.of_useCase`
- 正しさと適合：`Proposition.Holds`・`Requirement.Holds`・`Artifact.Correct`・`Artifact.Conforms`・`Artifact.Correct.useCaseRealized`

## ほかとのつながり

- ユースケースが振る舞いにあり、振る舞いと噛み合うこと（`Artifact.UseCasesBehave`・`Artifact.UseCasesCoherent`）は、仕様の条件として[成果物](../Artifact/artifact.md)が持つ。
- 差分の変更後の成果物が正しいかは[検証](../Verification/verification.md)で、適合するかは[適合の検査](../Conformance/conformance.md)で確かめる。
- 正しく適合する成果物のうちで、区域のソースの費用が最小のものを、[開発者](../Developer/developer.md)が持つ。
