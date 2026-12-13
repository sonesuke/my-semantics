---
type: concept
title: ルール
description: 成果物が従う決まり。ソースの書き方の決まり（設計ルール）と、作業や環境の進め方の決まり（運用ルール）があり、どちらも要件から決まる。
tags: [development, rule]
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# ルール

「秘密情報をソースに書かない」は設計ルールで、「main への直接の push を禁じる（ブランチ保護）」は運用ルールである。どちらも、「ISMS を満たす」という[制約](../Constraint/constraint.md)から来た[要件](../Requirement/requirement.md)から決まる。運用ルールは、ドキュメントや IaC として成果物の中に表現される。実際に守られているかは、監査の話で、このモデルでは問わない。

## Lean で読むもの

- `Model.lean`：`Rule.Kind`・`Rule`
- `Genre.lean`：`Rule.Reader.Question.rule`・`Rule.Reader.Question.ruleBasis`・`Rule.Move.rule`・`Rule.Move.ruleBasis`・`Rule.genre`

## ほかとのつながり

- ルールは、[要件](../Requirement/requirement.md)から決まる。設計ルールには[ソース](../Source/source.md)が従う。
- 成果物は、ルールとその出どころを持つ。出どころが断面にあるか、運用ルールが表現されているか、制約がルールに落ちているかは、成果物について言うので、[成果物](../Artifact/artifact.md)の `Model.lean` に置く：`Artifact.RulesGrounded`・`Rule.ExpressedIn`・`Artifact.OperationsExpressed`・`Artifact.ConstraintsRuled`。適合は[正しさと適合](../Correctness/correctness.md)に置く：`Artifact.Conforms`
- 差分の変更後のソースが設計ルールに適合するかは、[適合の検査](../Conformance/conformance.md)で確かめる。
- ルールを覚える費用とソースを読む費用は、[開発者](../Developer/developer.md)が持つ。
