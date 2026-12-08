---
type: concept
title: 要求
description: 「〈アクター〉が〈何か〉する、のを実現しろ」。要件は要求から導かれ、要件を書く「要求の言葉」は要求の語である。要求を求める行為は履歴に溶け、要求の中身は断面に残る。
tags: [development, need, requirement]
sources:
  - resource: ./Model.lean
  - resource: ../Artifact/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-07T00:00:00Z" }
---

# 要求

「開発者が、過去の Issue と PR を読まずに、今有効な要件を知る、のを実現しろ」が要求である。これを満たされたかを判断できる条件に詰めると、「要件は、どれもドキュメントに正本がある」のような[要件](../Requirement/requirement.md)になる。要求一つから、要件がいくつも導かれる。

## Lean で読むもの

- `Model.lean`：`Actor`・`Act`・`Need`・`Need.words`
- 要求と要件の結びつきは、成果物について言うので、[成果物](../Artifact/artifact.md)の `Model.lean` に置く：`Artifact.Derived`・`Artifact.needWords`・`Artifact.SpeaksNeeds`・`Artifact.ChangeRequest.requestWorded_iff_of_speaksNeeds`

## 要求と要件

| | 要求 | 要件 |
| --- | --- | --- |
| 形 | 〈アクター〉が〈何か〉する、のを実現しろ | 満たされたかを判断できる条件 |
| 問うこと | 実現したか | 成り立つか |
| 数 | 一つ | 一つの要求から、いくつも導かれる |

- 要求を求める行為（なぜを持つ Issue）は、作業とともに履歴に溶ける。要求の中身は、要件と同じく仕様（`Artifact.Spec`）に入り、断面に残る（[Task](../Task/task.md) の「断面の語と作業の語」）。
- 要件が要求を指していれば、要件が誰の何のためにあるかを、過去の Issue を読まずに断面で読める。
- 要求と、それから導かれた要件は、同じユースケースのドキュメントに書く（[成果物](../Artifact/artifact.md)の「仕様のドキュメントの種類」）。
- 要件を「要求の言葉」で書く（[Task](../Task/task.md) の作業の既定の形）とは、要件の語が要求の語であることである。
