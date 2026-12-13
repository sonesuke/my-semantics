---
type: concept
title: 設計ルール
description: ソースが従う決まり。要件か制約を出どころに持ち、ソース一つずつが適合するかを問われる。成果物は、設計ルールを持つが、定めない。
tags: [development, rule]
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# 設計ルール

「自動で確かめられることは CI で確かめる」は設計ルールである。「一人で開発する」という[制約](../Constraint/constraint.md)から決まり、どのソースもこれに従うかを問われる。

## Lean で読むもの

- `Model.lean`：`Rule`・`Rule.Basis`
- `Genre.lean`：`Rule.Reader.Question.rule`・`Rule.Reader.Question.ruleBasis`・`Rule.Move.rule`・`Rule.Move.ruleBasis`・`Rule.genre`

## ほかとのつながり

- 設計ルールは、[要件](../Requirement/requirement.md)と[制約](../Constraint/constraint.md)から決まり、[ソース](../Source/source.md)が従う。
- 成果物は、設計ルールとその出どころを持つ。出どころが断面にあるか、ソースが設計ルールに適合するかは、成果物について言うので、[成果物](../Artifact/artifact.md)の `Model.lean` に置く：`Rule.Basis.In`・`Artifact.RulesGrounded`。適合は[正しさと適合](../Correctness/correctness.md)に置く：`Artifact.Conforms`
- 差分の変更後のソースが設計ルールに適合するかは、[適合の検査](../Conformance/conformance.md)で確かめる。
- ルールを覚える費用とソースを読む費用は、[開発者](../Developer/developer.md)が持つ。
