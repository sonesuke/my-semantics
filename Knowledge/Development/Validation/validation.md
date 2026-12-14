---
type: concept
title: 妥当性確認
description: 習得と利用の時間を分けて、繰り返し使うときの費用を読む例。
tags: [development, validation, cost]
sources:
  - resource: ./Cost.lean
  - resource: ../Persona/Use.lean
generated: { by: "openai/gpt-6.3-astra", at: "2026-12-14T14:43:30Z" }
---

# 妥当性確認

## どの時間を数えるか

[ペルソナ](../Persona/persona.md)が前日に出金の位置を覚え、翌朝 ATM を使う。夜の間は費用に入らない。出金に取りかかってから別の画面を開いて戻った一分は、利用時間の中で一度だけ数える。途中で諦めた記録を、短時間で出金できた例に混ぜない。

## 何回で元が取れるか

案内を毎回たどると三分、位置を覚えるのに六十分かけると毎回一分で済むとする。三十回ならどちらも九十分になる。既に位置を知っている人には、この六十分を当てはめられない。

## Lean で読むもの

- [ペルソナ](../Persona/persona.md)の `Use.lean`：`Persona.Trial.Use`
- `Cost.lean`：`Validation.Cost`・`Persona.Trial.Use.cost`・`Validation.Cost.total`
