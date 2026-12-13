---
type: concept
title: アクター
description: 成果物を使う者の種類。種類ごとに値の型があり、john はその値である。Development のほかの節に依存しない、いちばん下の節である。
tags: [development, actor]
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
  - resource: ../UseCase/Model.lean
  - resource: ../Artifact/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# アクター

## シナリオの「誰」を読む

「john が依頼し、bob が送る」という場面なら、登場する一人ひとりは `Actor.Value`、シナリオ全体の主体と各操作の担当は[ユースケース](../UseCase/use-case.md)の `UseCase` と `UseCase.Step` で読む。仕様全体でどんな種類のアクターが登場するかを調べるときは、[成果物](../Artifact/artifact.md)の `Artifact.Spec.actors` に進む。

## Lean で読むもの

- `Model.lean`：`Actor`・`Actor.Member`・`Actor.Value`・`Actor.Value.actor`
- `Genre.lean`：`Actor.Reader.Question.who`・`Actor.Move.actor`・`Actor.genre`
- [成果物](../Artifact/artifact.md)の `SpecDocument.lean`：`Artifact.Spec.Kind.genre`
- [成果物](../Artifact/artifact.md)の `Spec.lean`：`Artifact.Spec.actors`
- [ユースケース](../UseCase/use-case.md)の `Model.lean`：`UseCase`・`UseCase.Step`
