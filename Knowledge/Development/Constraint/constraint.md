---
type: concept
title: 制約
description: システムに対する、選べない条件。ユースケースと並ぶ断面の基礎で、ほかの何かから導かれない。設計ルールは、要件と制約から決まる。
tags: [development, constraint, rule]
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
  - resource: ../Rule/Model.lean
  - resource: ../Artifact/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-07T00:00:00Z" }
---

# 制約

「一人で開発する」は制約である。選べないので、そこから「自動で確かめられることは CI で確かめる」という設計ルールが決まる。設計ルールの理由は、この制約を指していれば、決めたときの Issue を探さずに分かる。

## Lean で読むもの

- `Model.lean`：`Constraint`
- `Genre.lean`：`Constraint.Reader.Question.constraint`・`Constraint.Move.constraint`・`Constraint.genre`
- [要件](../Requirement/requirement.md)の `Model.lean`：`Requirement.Basis`
- [要件](../Requirement/requirement.md)の `Genre.lean`：`Requirement.Move.requirements`
- [設計ルール](../Rule/rule.md)の `Model.lean`：`Rule.Basis`
- [成果物](../Artifact/artifact.md)の `Model.lean`：`Rule.Basis.In`・`Artifact.RulesGrounded`

## 断面の基礎と、そこから決まるもの

```
ユースケース ──洗い出す──→ 振る舞い ──┐
                                      ├──→ 要件 ──┐
制約 ─────────────────────────────────┴───────────┴──決める──→ 設計ルール
```

- 基礎は、[ユースケース](../UseCase/use-case.md)と制約。どちらも、ほかの何かから導かれない。
- [要件](../Requirement/requirement.md)は振る舞いか制約から来て、設計ルールは要件と制約から決まる。
- 制約は仕様（`Artifact.Spec`）に入るので、リファクタリングは制約も変えない。

## 制約と縛り

| | 制約 | 縛り |
| --- | --- | --- |
| 何に対する条件か | システム | 作業（Task） |
| どこにあるか | 断面に残る | 作業とともに履歴に溶ける |
| 例 | 正本は Lean で書く | リファクタリングは仕様を変えない（`PullRequest.Keeps`） |
