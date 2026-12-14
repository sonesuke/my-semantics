---
type: concept
title: ペルソナ
description: 同じ目的を持つ個体の背景知識や嗜好の違いと、操作を分担する例。
tags: [development, persona]
sources:
  - resource: ./Model.lean
  - resource: ../Actor/Model.lean
  - resource: ../UseCase/Model.lean
generated: { by: "openai/gpt-6.3-astra", at: "2026-12-14T14:34:00Z" }
---

# ペルソナ

## 同じメニューを誰が使うか

ATM で現金を手に入れたい二人を比べる。出金ボタンの位置を覚えていても、案内を一つずつ読みたい人はいる。位置を知っているかと、手早く済ませたいかは、別々に考える。二人に共通する目的は[アクター](../Actor/actor.md)で読む。

## 一つの使い方を誰が担うか

経理担当者が入金の照合を依頼し、会計システムが銀行から明細を取得する。依頼した人に銀行 API の知識を求めるかを考えるときは、[ユースケース](../UseCase/use-case.md)で明細を取得する一歩の担い手を確かめる。

## Lean で読むもの

- `Model.lean`：`Persona`・`Persona.goals`
