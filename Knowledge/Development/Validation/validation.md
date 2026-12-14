---
type: concept
title: 妥当性確認
description: 同じ目的で実装を比べ、背景知識や利用回数で優劣が逆転する理由を追う。
tags: [development, validation, cost]
sources:
  - resource: ./Comparison.lean
  - resource: ./Menu.lean
  - resource: ./Cost.lean
  - resource: ../Persona/Use.lean
generated: { by: "openai/gpt-6.3-astra", at: "2026-12-14T14:49:00Z" }
---

# 妥当性確認

## 照会ができれば現金を得られるか

[検証](../Verification/verification.md)では、照会を選んで残高が表示されたら、[観測](../Observation/observation.md)の `UseCase.RealizedBy` で期待との一致を確かめられる。ところが目的が出金なら、この想定自体に無理がある。`UseCase.Followed` で列を照らした例（`ATM.other_route`）では、同じ人が「現金はこちら」を選ぶと、想定から外れて現金を得る。

想定がないときも、[ペルソナの試行](../Persona/persona.md)から直接 `Validation.Outcome.NoWorse` に進める。比較するのはそのときの記録で、次も同じ選択をするとは限らない。

## どの時間を数えるか

[ペルソナ](../Persona/persona.md)が前日に出金の位置を覚え、翌朝 ATM を使う。夜の間は費用に入らない。出金に取りかかってから別の画面を開いて戻った一分は、利用時間の中で一度だけ数える。途中で諦めた記録を、短時間で出金できた例に混ぜない。

## 何回で元が取れるか

案内を毎回たどると三分、位置を覚えるのに六十分かけると毎回一分で済むとする。三十回ならどちらも九十分になる。既に位置を知っている人には、この六十分を当てはめられない。

この例の二つのメニューは照会と出金の仕様を共有する。案内を加えた実装だけが「現金はこちら」にも応じる（`ATM.same_spec`）。観測の前提は `ATM.Observed`、初回と三十一回の判断は `ATM.reversals` でたどれる。時間は例のために置いた値である。

## Lean で読むもの

- [ペルソナ](../Persona/persona.md)の `Use.lean`：`Persona.Trial.Use`
- `Cost.lean`：`Validation.Cost`・`Persona.Trial.Use.cost`・`Validation.Cost.total`
- `Comparison.lean`：`UseCase.Followed`・`Validation.Outcome`・`Validation.Outcome.NoWorse`・`Validation.Outcome.Better`
- `Menu.lean`：`Validation.Menu.ATM`・`Validation.Menu.ATM.Observed`
