---
type: concept
title: アクター
description: 成果物を使う者の種類。種類ごとに値の型があり、john はその値である。Development のほかの節に依存しない、いちばん下の節である。
tags: [development, actor]
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
  - resource: ../UseCase/Model.lean
  - resource: ../Need/Model.lean
  - resource: ../Artifact/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# アクター

アクターは、システムの外にいて成果物を使う者の種類で、種類ごとに値の型がある。たとえば、利用者や開発者が種類で、john は利用者の値である。どの種類の値も、アクターの値（`Actor.Value`）である。アクターは、[ユースケース](../UseCase/use-case.md)の主体として起点で（「john が」）、[要求](../Need/need.md)の操作の対象として終点で（「bob が止められる」）語られる。

## Lean で読むもの

- `Model.lean`：`Actor`・`Actor.Member`・`Actor.Value`・`Actor.Value.actor`
- `Genre.lean`：`Actor.Reader.Question.who`・`Actor.Move.actor`・`Actor.genre`
- [成果物](../Artifact/artifact.md)の `Model.lean`：`Artifact.Spec.Kind.genre`・`Artifact.actors`
- [ユースケース](../UseCase/use-case.md)の `Model.lean`：`Actor.Known`・`Actor.Known.Represents`・`UseCase.KnowsSubject`
- [要求](../Need/need.md)の `Model.lean`：`Need`
