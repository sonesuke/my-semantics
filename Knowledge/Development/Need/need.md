---
type: concept
title: 要求
description: 「〈アクター〉が〈何か〉する」を、制約を満たす形で実現する。〈何か〉は目的で、ユースケースで実現される。要件は要求から導かれ、要件を書く「要求の言葉」は要求の語である。要求を求める行為は履歴に溶け、要求の中身は断面に残る。
tags: [development, need, requirement]
sources:
  - resource: ./Model.lean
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
- ユースケースのドキュメント（`Model.lean`）：`Need.Reader.Question.act`・`Need.Reader.Question.flow`・`Need.Move.useCase`・`Need.Move.flow`・`Need.genre`。因子と水準の働きは[振る舞い](../Behavior/behavior.md)の `Behavior.Move.factors` を、要件の働きは[要件](../Requirement/requirement.md)の `Requirement.Move.requirements` を使う
- 主体のアクター：`Actor`（[アクター](../Actor/actor.md)）
- 断面のアクター：`Artifact.actors`・`Artifact.subject_mem_actors`（[成果物](../Artifact/artifact.md)）
- 目的を実現する使い方は、[ユースケース](../UseCase/use-case.md)である：`UseCase`
- 要求と要件・制約・振る舞いの結びつきは、成果物について言うので、[成果物](../Artifact/artifact.md)の `Model.lean` に置く：`Artifact.UseCasesBehave`・`Artifact.UseCasesCoherent`・`Artifact.UseCasesLeveled`・`Artifact.Derived`・`Artifact.needWords`・`Artifact.SpeaksNeeds`。要求が実現されているかは、[正しさと適合](../Correctness/correctness.md)の `Model.lean` に置く：`Need.UseCaseRealizedIn`・`Constraint.SatisfiedBy`・`Need.Realized`・`Need.not_realized_of_violates`・`Need.Realized.of_useCase`・`Artifact.Correct.useCaseRealized`。変更要件が要求の言葉で書かれているかは、[変更要件](../ChangeRequest/change-request.md)の `Model.lean` に置く：`Artifact.ChangeRequest.requestWorded_iff_of_speaksNeeds`

## 要求と要件

| | 要求 | 要件 |
| --- | --- | --- |
| 形 | 〈アクター〉が〈何か〉する、を制約を満たす形で実現する | 満たされたかを判断できる条件 |
| 問うこと | 実現したか | 成り立つか |
| 数 | 一つ | 一つの要求から、いくつも導かれる |

- 要求を求める行為（なぜを持つ Issue）は、作業とともに履歴に溶ける。要求の中身は、要件と同じく仕様（`Artifact.Spec`）に入り、断面に残る（[Task](../Task/task.md) の「断面の語と作業の語」）。
- 〈何か〉は目的（ログインする、など）で、一つの操作ではない。目的は、ユースケース（主な流れと、それ以外の流れ）で実現される。ユースケースが実現されたかは、観測される畳み込みとの照合で決まる。
- アクターは、因子ではなく、名前と一員を持つ（利用者 = {john, alice, bob}）。ユースケースは使い方を表すので使う者がいて、アクターの一員は、振る舞いの主体として起点で（「john が」）、対象として終点で（「bob が止められる」）語られる。
- アクターの一員が因子の水準に表されるのは、システムがそれが誰かを知り、それで振る舞いが変わるときに限る。ログインは、起点の主体 john を、終点で因子「ログイン中の人」の水準が表す使い方である。その水準は、利用者の一員 john との対応で結ぶので、john を二通りに書かない（[アクター](../Actor/actor.md)の「因子と分ける」）。
- 制約は、特定の要求に付かず、断面に独立してある。どの要求を実現するときにも、断面のすべての制約がかかる。制約を一つでも破れば、どの要求も実現されていない。
- 要件が要求を指していれば、要件が誰の何のためにあるかを、過去の Issue を読まずに断面で読める。
- 要求と、そのユースケースと、それから導かれた要件は、同じユースケースのドキュメントに書く（[成果物](../Artifact/artifact.md)の「仕様のドキュメントの種類」）。
- 要件を「要求の言葉」で書く（[Task](../Task/task.md) の作業の既定の形）とは、要件の語が要求の語であることである。
