---
type: concept
title: ジャーニー
description: ペルソナの目的を出会いから妥当性確認まで追い、早く離れる利点と、使い続けて費用が逆転する時点を調べる。
tags:
  - promotion
  - journey
sources:
  - resource: ./Model.lean
  - resource: ./Cost.lean
  - resource: ../../Development/UseCase/Model.lean
  - resource: ../../Development/Validation/Comparison.lean
  - resource: ../../Development/Validation/Cost.lean
generated:
  by: openai/gpt-6.3-astra
  at: "2026-12-20T10:30:00Z"
---

# ジャーニー

[支出を表にする例](../promotion.md)では、[ユースケース](../../Development/UseCase/use-case.md)には「明細を取り込む」という操作が現れ、ジャーニーには「対応形式を調べた手引き」が現れる。二つを照らし合わせるときは、同じ人が同じ表を得ようとしているかを先に確かめる。手引きを開くことをプロダクトの操作に置き換える必要はない。

## 誰にとって離れてよかったか

取り込みに一度失敗しても、設定を変えれば表ができる人まで引き返させると、その人の機会を失う。対応する形式が一つもなく、どう試しても表ができない人とは分けて考える。[妥当性確認](../../Development/Validation/validation.md)の試行条件を変えたら、この区別も見直す。

## 何回目から時間を取り戻せるか

毎月二分ずつ短縮できても、最初に余分に四分かかれば、二か月目は同額で三か月目から得になる。手引きを探すのにさらに二分かかれば四か月目まで延びる。利用中にも同じ手引きを開くなら、そのときの時間は利用の時計で測り、最初の四分には含めない。

## Lean で読むもの

- `Model.lean`：`Knowledge.Promotion.Route`・`Knowledge.Promotion.Journey`・`Knowledge.Promotion.Scenario`・`Knowledge.Promotion.Scenario.ofUseCase`・`Knowledge.Promotion.Journey.scenario`・`Knowledge.Promotion.Journey.Fits`・`Knowledge.Promotion.Journey.End`・`Knowledge.Promotion.Journey.End.Success`
- `Cost.lean`：`Knowledge.Promotion.Journey.spent`・`Knowledge.Promotion.Journey.End.NoWorseExit`・`Knowledge.Promotion.Journey.cost`・`Knowledge.Promotion.Journey.crossover`
- [ユースケース](../../Development/UseCase/use-case.md)の `Model.lean`：`UseCase`
- [妥当性確認](../../Development/Validation/validation.md)の `Comparison.lean`：`Validation.Outcome`
- [妥当性確認](../../Development/Validation/validation.md)の `Cost.lean`：`Validation.Cost`
