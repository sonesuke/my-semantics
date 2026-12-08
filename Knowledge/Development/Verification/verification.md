---
type: concept
title: 検証
description: 変更後の振る舞いの組み合わせごとに、観測が期待値と同じであることを確かめたか、確かめない理由を持つ。要件・ルールについても同じく持つ。足りない部分を書かずに済ませることはできない。確かめない部分がなければ、成果物は正しく、ルールに適合する。
tags: [development, verification]
sources:
  - resource: ./Model.lean
  - resource: ../Behavior/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-23T00:00:00Z" }
---

# 検証

検証（`Verification`）は、差分の変更後について、期待される振る舞いと観測される振る舞いが同じであることを、組み合わせ一つずつ確かめる（`Behavior.Matches`、[振る舞い](../Behavior/behavior.md)）。要件が成り立つことと、設計ルールに適合することも、今は同じ枠で確かめる。変更後のどの要件・振る舞いの組み合わせ・ルールにも、確かめたか、確かめない理由を持つかのどちらかを持たせる（逸脱＋理由の段、`Admits`、[規則の強さ](../../Discipline/discipline.md)）。

## Lean で読むもの

`Model.lean` に、次の順で置いている。

- 証拠と確かめた：`Evidence`・`Evidence.Observed`・`Evidence.Exercises`・`Coverage.Checked`・`Coverage`・`Coverage.justifications`
- 検証：`Behavior.Matches`・`Verification`・`Verification.behaviorJustifications`・`Verification.uncovered`
- 定理：`Coverage.holds_of_justification_none`・`Coverage.justification_none_of_justifications_nil`・`Verification.behaviors_realized`・`Verification.realizes_of_uncovered_nil`

## ほかとのつながり

- 組み合わせは、因子ごとの水準を掛け合わせた一覧（`Factor.cases`）から取る。一覧にはどの組み合わせもあるので、一覧をすべて確かめれば、振る舞いは実現されている。組み合わせが多すぎて確かめないものは、理由を持つ。
- 同じ証拠（e2e テストなど）を、いくつもの組み合わせや要件の確かめたで使ってよい（[Issue](../Issue/issue.md) の「二つの検証」）。CI のように自動で確かめられた証拠は、書き写さずにすべてで使える。
- 確かめない部分がなければ要件が成り立つことが、要求の充足の根拠になる（[要件](../Requirement/requirement.md)）。
- 確かめない部分の理由は、PR の逸脱として承認の費用に加わる（[PR](../PullRequest/pull-request.md) の「既定路線と逸脱」）。
