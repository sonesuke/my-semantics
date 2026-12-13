---
type: concept
title: アクター
description: 成果物を使う者の種類。名前と、その一員を持つ。因子とは別の種類のもので、システムがその一員を知るときだけ、因子の水準との対応で結ばれる。Development のほかの節に依存しない、いちばん下の節である。
tags: [development, actor]
sources:
  - resource: ./Model.lean
  - resource: ../UseCase/Model.lean
  - resource: ../Need/Model.lean
  - resource: ../Artifact/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# アクター

利用者 = {john, alice, bob} がアクターである。利用者が名前で、john・alice・bob がその一員である。アクターは、システムの外にいて成果物を使う者で、[ユースケース](../UseCase/use-case.md)の主体として起点で（「john が」）、[要求](../Need/need.md)の操作の対象として終点で（「bob が止められる」）語られる。

## Lean で読むもの

- `Model.lean`：`Actor`・`Actor.Member`・`Actor.Reader.Question.who`・`Actor.Move.actor`・`Actor.genre`
- [成果物](../Artifact/artifact.md)の `Model.lean`：`Artifact.Spec.Kind.genre`・`Artifact.actors`
- [ユースケース](../UseCase/use-case.md)の `Model.lean`：`Actor.Known`・`Actor.Known.Represents`・`UseCase.KnowsSubject`
- [要求](../Need/need.md)の `Model.lean`：`Need`

## 因子と分ける

アクターを[振る舞い](../Behavior/behavior.md)の因子にしない理由は、`Actor` にある。

システムが一員を知り、それで振る舞いが変わるときは、因子の水準が一員を表す。ログインの主な流れは、終わりに「ログイン中の人 = john」になる。このとき john を水準として書き直さず、因子「ログイン中の人」の水準と、利用者の一員との対応で結ぶ。一員は一度だけ書き、水準は対応で一員を指すので、同じ一員を二通りに書かずに済む。

## ほかとのつながり

- アクターは、`Development/` のほかの節を参照しない。仕様のドキュメントの参照の段で、アクターがいちばん下にあるのと揃う（[成果物](../Artifact/artifact.md)の「仕様のドキュメントの種類」）。
- アクターは、要求に登場することで断面にある。成果物は、アクターを別に持たない。
