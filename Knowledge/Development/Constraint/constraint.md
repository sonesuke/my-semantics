---
type: concept
title: 制約
description: 外から来る、システムに対する選べない条件。外の言葉で書かれ、そこから来る要件がこのリポジトリの言葉に落とし、ルール（設計ルールと運用ルール）はその要件から決まる。
tags:
  - development
  - constraint
  - rule
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
  - resource: ../Requirement/Model.lean
  - resource: ../Artifact/Model.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-13T00:00:00Z"
---

# 制約

「ISMS を満たす」は制約である。外から来て、外の言葉で書かれている。それをこのリポジトリの言葉に落とすのが、そこから来る[要件](../Requirement/requirement.md)で、落ちた先が[ルール](../Rule/rule.md)（設計ルールか運用ルール）である。

## 外から来た条件を成果物までたどる

- **どこから来た条件か。** 元の規格や組織の方針を指す箇所は `Constraint.origins` を見る。
- **この開発で何を守ることにしたか。** [要件](../Requirement/requirement.md)の `Requirement.Basis` で制約とのつながりを読み、そこから定めた決まりは[ルール](../Rule/rule.md)の `Constraint.RuledBy` でたどる。
- **今の成果物で充足されているか。** 判定の対象を知るには、[成果物](../Artifact/artifact.md)の `Constraint.FulfilledIn` を読む。

## Lean で読むもの

- `Model.lean`：`Constraint`・`Constraint.Origin`・`Constraint.origins`
- `Genre.lean`：`Constraint.Reader.Question.constraint`・`Constraint.Reader.Question.origin`・`Constraint.Move.constraint`・`Constraint.Move.origin`・`Constraint.genre`
- [要件](../Requirement/requirement.md)の `Model.lean`：`Requirement.Basis`
- [要件](../Requirement/requirement.md)の `Genre.lean`：`Requirement.Move.requirements`
- [ルール](../Rule/rule.md)の `Model.lean`：`Constraint.RuledBy`
- [成果物](../Artifact/artifact.md)の `Spec.lean`：`Artifact.Spec.Derived`・`Artifact.Spec.ConstraintsRuled`
- [成果物](../Artifact/artifact.md)の `Model.lean`：`Constraint.FulfilledIn`
