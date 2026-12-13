---
type: concept
title: SSoT
description: 同じ事実を、ずれ得る二か所に置かないこと。ずれない写しは問題にならず、ずれ得る写しも理由があれば認める（逸脱の段）。
tags: [development, ssot]
sources:
  - resource: ./Model.lean
  - resource: ../Artifact/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# SSoT

問題は二か所にあることではなく、ずれ得ることである。誰が読むかによらず[成果物](../Artifact/artifact.md)を見れば決まるので、[正しさと適合](../Correctness/correctness.md)と並ぶ成果物の性質として問う。

## Lean で読むもの

- 写し：`Place.DerivedFrom`・`Artifact.ChecksMatch`・`Place.Cites`・`Artifact.SyncedCopy`・`Artifact.JustifiedCopy`
- SSoT：`Artifact.SingleSource`・`Artifact.singleSource_iff_of_leveled`・`Artifact.SingleSource.synced_of_no_justified`

## このリポジトリでの当てはめ

- 要件や設計ルールを書いたドキュメントと、それを実現するソースは、抽象度が違う（`Artifact.Leveled`、[成果物](../Artifact/artifact.md)）。二つがずれても写しのずれではなく、[正しさと適合](../Correctness/correctness.md)の問題になる。SSoT が問題になるのは、ドキュメントがソースの抽象度まで降りて言い直したときである。
- 説明の md は Lean の正本の読み物で、Lean の定義を言い直さない（`README.md` の「知識の書き方」）。言い直すと、手で書いた写しになり、SSoT に反する。
- md の「Lean で読むもの」に並べた名前は、CI の検査で一致が確かめられる、ずれない写しである。

## ほかとのつながり

- 理由つきの写しを入れることは、PR の逸脱になる（[PR](../PullRequest/pull-request.md) の「既定路線と逸脱」）。写しのそばに置く理由は、[理由](../../Discipline/Justification/justification.md)の一つである。
