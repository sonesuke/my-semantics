---
type: concept
title: アクター
description: 成果物を使う人や外部システムの目的と、シナリオに登場する個々のアクターの読み方。
tags: [development, actor]
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
  - resource: ../Persona/Model.lean
  - resource: ../UseCase/Model.lean
  - resource: ../Artifact/Model.lean
generated: { by: "openai/gpt-6.3-astra", at: "2026-12-14T14:34:00Z" }
---

# アクター

## 異なる使い方を同じ目的で比べる

ATM でカードを使って出金するときも、スマートフォンを使って出金するときも、利用者の目的は「現金を手に入れる」だ。同じ利用者が「残高を知る」ために ATM を使うこともある。二つの出金方法を比べるときは、`Actor.goals` のうち前者に着目する。

銀行の API を使う会計システムなら、「請求と入金を照合する」が目的になる。銀行側で明細の送信が終わっても、会計システムが照合を終えたかどうかはそれだけでは分からない。

## シナリオの「誰」を読む

「john が依頼し、bob が送る」という場面なら、登場する一人ひとりは [ペルソナ](../Persona/persona.md)、シナリオ全体の主体と各操作の担当は[ユースケース](../UseCase/use-case.md)の `UseCase` と `UseCase.Step` で読む。仕様全体でどんな種類のアクターが登場するかを調べるときは、[成果物](../Artifact/artifact.md)の `Artifact.Spec.actors` に進む。

## Lean で読むもの

- `Model.lean`：`Goal`・`Actor`・`Actor.goals`・`Actor.Member`
- `Genre.lean`：`Actor.Reader.Question.who`・`Actor.Move.actor`・`Actor.genre`
- [成果物](../Artifact/artifact.md)の `SpecDocument.lean`：`Artifact.Spec.Kind.genre`
- [成果物](../Artifact/artifact.md)の `Spec.lean`：`Artifact.Spec.actors`
- [ユースケース](../UseCase/use-case.md)の `Model.lean`：`UseCase`・`UseCase.Step`
