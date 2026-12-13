---
type: concept
title: 要求
description: 「〈アクター〉が〈何か〉する」を、制約を満たす形で実現する。〈何か〉は目的で、ユースケースで実現される。要件は要求から導かれ、要件を書く「要求の言葉」は要求の語である。要求を求める行為は履歴に溶け、要求の中身は断面に残る。
tags: [development, need, requirement]
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
  - resource: ../Artifact/Model.lean
  - resource: ../Correctness/Model.lean
  - resource: ../UseCase/Model.lean
  - resource: ../Actor/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-09T00:00:00Z" }
---

# 要求

「開発者が、過去の Issue と PR を読まずに、今有効な要件を知る」を、制約（「正本は Lean で書く」など）を満たす形で実現する、が要求である。これを満たされたかを判断できる条件に詰めると、「要件は、どれもドキュメントに正本がある」のような[要件](../Requirement/requirement.md)になる。要求一つから、要件がいくつも導かれる。

## Lean で読むもの

- `Model.lean`：`Goal`・`Need`・`Need.words`
- `Genre.lean`：`Need.Reader.Question.act`・`Need.Reader.Question.flow`・`Need.Move.useCase`・`Need.Move.flow`・`Need.genre`
- [振る舞い](../Behavior/behavior.md)の `Genre.lean`：`Behavior.Move.factors`
- [要件](../Requirement/requirement.md)の `Genre.lean`：`Requirement.Move.requirements`
- [アクター](../Actor/actor.md)の `Model.lean`：`Actor`
- [成果物](../Artifact/artifact.md)の `Model.lean`：`Artifact.actors`・`Artifact.UseCasesBehave`・`Artifact.UseCasesCoherent`・`Artifact.UseCasesLeveled`・`Artifact.Derived`・`Artifact.needWords`・`Artifact.SpeaksNeeds`
- [ユースケース](../UseCase/use-case.md)の `Model.lean`：`UseCase`
- [正しさと適合](../Correctness/correctness.md)の `Model.lean`：`Need.UseCaseRealizedIn`・`Constraint.SatisfiedBy`・`Need.Realized`

## 要求と要件

| | 要求 | 要件 |
| --- | --- | --- |
| 形 | 〈アクター〉が〈何か〉する、を制約を満たす形で実現する | 満たされたかを判断できる条件 |
| 問うこと | 実現したか | 成り立つか |
| 数 | 一つ | 一つの要求から、いくつも導かれる |

- 要求を求める行為（なぜを持つ Issue）は、作業とともに履歴に溶ける。要求の中身は、要件と同じく仕様（`Artifact.Spec`）に入り、断面に残る（[Task](../Task/task.md) の「断面の語と作業の語」）。
- 〈何か〉は目的（ログインする、など）で、一つの操作ではない。目的は、ユースケース（主な流れと、それ以外の流れ）で実現される。ユースケースが実現されたかは、観測される畳み込みとの照合で決まる。
- アクターは、因子ではなく、成果物を使う者の種類である（利用者の値が john）。ユースケースは使い方を表すので使う者がいて、アクターの値は、振る舞いの主体として起点で（「john が」）、対象として終点で（「bob が止められる」）語られる。
- アクターの値が因子の水準に表されるのは、システムがそれが誰かを知り、それで振る舞いが変わるときに限る。ログインは、起点の主体 john を、終点で因子「ログイン中の人」の水準が表す使い方である。その水準は、利用者の値 john との対応で結ぶので、john を二通りに書かない（[ユースケース](../UseCase/use-case.md)の `Actor.Known`）。
- 制約は、特定の要求に付かず、断面に独立してある。どの要求を実現するときにも、断面のすべての制約がかかる。制約を一つでも破れば、どの要求も実現されていない。
- 要件が要求を指していれば、要件が誰の何のためにあるかを、過去の Issue を読まずに断面で読める。
- 要求と、そのユースケースと、それから導かれた要件は、同じユースケースのドキュメントに書く（[成果物](../Artifact/artifact.md)の「仕様のドキュメントの種類」）。
- 要件を「要求の言葉」で書く（[Task](../Task/task.md) の作業の既定の形）とは、要件の語が要求の語であることである。
