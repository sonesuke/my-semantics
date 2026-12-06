---
type: concept
title: 検証
description: 変更後のすべての要件・振る舞い・ルールについて、確かめたか、確かめない理由を持つ。足りない部分を書かずに済ませることはできない。確かめない部分がなければ、成果物は正しく、ルールに適合する。
tags: [development, verification]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-23T00:00:00Z" }
---

# 検証

検証（`Verification`）は、差分の変更後について、要件が成り立ち、振る舞いが実現され、設計ルールに適合することを確かめる。変更後のどの要件・振る舞い・ルールにも、確かめたか、確かめない理由を持つかのどちらかを持たせる（逸脱＋理由の段、`Admits`、[規則の強さ](../../Discipline/discipline.md)）。

## Lean で読むもの

`Model.lean` に、次の順で置いている。

- 証拠と確かめた：`Evidence`・`Evidence.Observed`・`Evidence.Exercises`・`Coverage.Checked`・`Coverage`・`Coverage.justifications`
- 検証：`Verification`・`Verification.uncovered`
- 定理：`Coverage.holds_of_justification_none`・`Coverage.justification_none_of_justifications_nil`・`Verification.realizes_of_uncovered_nil`

## ほかとのつながり

- 同じ証拠（e2e テストなど）を、いくつもの要件の確かめたで使ってよい（[Issue](../Issue/issue.md) の「二つの検証」）。CI のように自動で確かめられた証拠は、書き写さずにすべてで使える。
- 確かめない部分がなければ要件が成り立つことが、要求の充足の根拠になる（[要件](../Requirement/requirement.md)）。
- 確かめない部分の理由は、PR の逸脱として承認の費用に加わる（[PR](../PullRequest/pull-request.md) の「既定路線と逸脱」）。
