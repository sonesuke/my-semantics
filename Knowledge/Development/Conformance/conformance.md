---
type: concept
title: 適合の検査
description: 変更後の設計ルールごとに、どのソースも適合することを確かめたか、確かめない理由を持つ。期待と観測の照合ではないので、検証とは別の検査にする。
tags: [development, conformance, rule]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-08T00:00:00Z" }
---

# 適合の検査

適合の検査（`ConformanceCheck`）は、差分の変更後について、どのソースも設計ルールに従うことを確かめる。[検証](../Verification/verification.md)が期待される振る舞いと観測される振る舞いを照合するのに対し、適合の検査は、ソースの書き方が決まりに従うかを見る。

## Lean で読むもの

- `Model.lean`：`ConformanceCheck`・`ConformanceCheck.uncovered`・`ConformanceCheck.conforms_of_uncovered_nil`・`Verification.correct_conforms`

## ほかとのつながり

- 確かめたか、確かめない理由を持つかは、検証と同じ形（`Coverage`）で持つ。lint のように自動で確かめられた証拠は、書き写さずにすべてで使える。
- PR の本文は、検証と適合の検査を別々に持つ（`PullRequest.Body`）。確かめない理由は、どちらも PR の逸脱として承認で読む（[PR](../PullRequest/pull-request.md) の「既定路線と逸脱」）。
- 検証と適合の検査の両方で確かめない部分がなければ、成果物は正しく、設計ルールに適合する。
