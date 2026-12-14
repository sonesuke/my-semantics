---
type: concept
title: ペルソナ
description: 同じ目的を持つ個体の背景知識や嗜好の違いと、操作を分担する例。
tags: [development, persona]
sources:
  - resource: ./Model.lean
  - resource: ./Trial.lean
  - resource: ./Use.lean
  - resource: ../Observation/Model.lean
  - resource: ../Actor/Model.lean
  - resource: ../UseCase/Model.lean
generated: { by: "openai/gpt-6.3-astra", at: "2026-12-14T14:43:30Z" }
---

# ペルソナ

## 同じメニューを誰が使うか

ATM で現金を手に入れたい二人を比べる。出金ボタンの位置を覚えていても、案内を一つずつ読みたい人はいる。位置を知っているかと、手早く済ませたいかは、別々に考える。二人に共通する目的は[アクター](../Actor/actor.md)で読む。

## 出金に気づかなかったら

同じ人でも、案内から出金を見つける日もあれば、何も押さずに諦める日もある。後者を調べるとき、出金ボタンを押した人だけを集めると、案内の問題を見落とす。

`Trial.lean` の例では、開始時には現金を得ておらず、出金を押すと現金を得ると仮定した。この仮定を実機について確かめるには、[観測](../Observation/observation.md)を調べる。押したという記録だけでは、現金が出たかは分からない。

出金の位置を覚えてから試すと、同じ人でも選ぶ操作が変わり得る。覚える前の試行と区別し、達成したときの時間を[妥当性確認](../Validation/validation.md)で読む。

## 一つの使い方を誰が担うか

経理担当者が入金の照合を依頼し、会計システムが銀行から明細を取得する。依頼した人に銀行 API の知識を求めるかを考えるときは、[ユースケース](../UseCase/use-case.md)で明細を取得する一歩の担い手を確かめる。

## Lean で読むもの

- `Model.lean`：`Persona`・`Persona.goals`
- `Trial.lean`：`Persona.Action`・`Persona.Trial`・`Persona.Trial.result`・`Persona.Trial.Selects`・`Persona.Trial.Trace`・`Persona.Trial.GaveUp`・`Persona.Trial.Achieved`
- `Use.lean`：`Persona.Trial.missing`・`Persona.Trial.afterLearning`・`Persona.Trial.Use`
