---
type: concept
title: 検証
description: 変更後の振る舞いの組み合わせごとに、観測が期待値と同じであることを確かめたか、確かめない理由を持つ。要件は、確かめた振る舞いから論証したか、示さない理由を持つ。足りない部分を書かずに済ませることはできない。確かめない部分がなければ、成果物は正しい。設計ルールへの適合は、別の検査が確かめる。
tags: [development, verification]
sources:
  - resource: ./Model.lean
  - resource: ../Behavior/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-23T00:00:00Z" }
---

# 検証

検証（`Verification`）は、差分の変更後について、期待される振る舞いと観測される振る舞いが同じであることを、組み合わせ一つずつ確かめる（`Behavior.Matches`、[振る舞い](../Behavior/behavior.md)）。要件は観測できないので、直接は確かめず、確かめた振る舞いから論証で導く（`Requirement.ArguedFrom`）。設計ルールに適合することは、期待と観測の照合ではないので、検証とは別の[適合の検査](../Conformance/conformance.md)が確かめる。変更後のどの振る舞いの組み合わせにも、確かめたか、確かめない理由を持つかのどちらかを、どの要件にも、論証したか、示さない理由を持つかのどちらかを持たせる（逸脱＋理由の段、`Admits`、[規則の強さ](../../Discipline/discipline.md)）。

## Lean で読むもの

`Model.lean` に、次の順で置いている。

- 証拠と確かめた：`Evidence`・`Evidence.Observed`・`Evidence.Exercises`・`Coverage.Checked`・`Coverage`・`Coverage.justifications`
- 要件の論証：`Requirement.ArguedFrom`・`Argued`・`Argued.justifications`・`Argued.holds_of_justification_none`・`Argued.justification_none_of_justifications_nil`
- 検証：`Behavior.Matches`・`Verification`・`Verification.behaviorJustifications`・`Verification.uncovered`
- 定理：`Coverage.holds_of_justification_none`・`Coverage.justification_none_of_justifications_nil`・`Verification.behaviors_realized`・`Verification.requirements_hold`・`Verification.realizes_of_uncovered_nil`

## ほかとのつながり

- 組み合わせは、因子ごとの水準を掛け合わせた一覧（`Factor.cases`）から取る。一覧にはどの組み合わせもあるので、一覧をすべて確かめれば、振る舞いは実現されている。組み合わせが多すぎて確かめないものは、理由を持つ。
- 同じ証拠（e2e テストなど）を、いくつもの組み合わせの確かめたで使ってよい（[Issue](../Issue/issue.md) の「二つの検証」）。CI のように自動で確かめられた証拠は、書き写さずにすべてで使える。
- 確かめない組み合わせも示さない要件もなければ、要件が成り立つ（`Verification.requirements_hold`）。これが要件の充足の根拠になる（[要件](../Requirement/requirement.md)）。要求の実現は、ユースケースの振る舞いの照合が根拠になる（`Artifact.Correct.useCaseRealized`、[要求](../Need/need.md)）。
- 確かめない部分の理由は、PR の逸脱として承認の費用に加わる（[PR](../PullRequest/pull-request.md) の「既定路線と逸脱」）。
