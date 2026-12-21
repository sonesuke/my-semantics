---
type: concept
title: 主張
description: 支出の表を作る例で、試行から言える未達の範囲と、今の道具より早くなる回数の読み方を示す。
tags:
  - promotion
  - claim
sources:
  - resource: ./Model.lean
  - resource: ../../Development/Repository/Deploy.lean
  - resource: ../../Development/Validation/Comparison.lean
  - resource: ../Journey/Cost.lean
generated:
  by: openai/gpt-6.3-astra
  at: "2026-12-20T10:38:00Z"
---

# 主張

[支出の表を作る人](../promotion.md)に「明細を取り込めます」と知らせる前に、[デプロイ](../../Development/Repository/repository.md)と[妥当性確認](../../Development/Validation/validation.md)を照らし合わせる。取り込みという操作が残っていても、日付を読み取る実装が変わっていれば、以前の明細で試し直す理由がある。

## 向かないと伝えるとき

「この人がこの形式の明細を取り込んだ試行では、支出の表ができなかった」と伝えれば、同じ形式を使う人は検討を早く切り上げられる。設定を変えたら達成できるかもしれないので、[ジャーニー](../Journey/journey.md)のどの経過でも達成できないとまでは言えない。

## 何回使う人に勧めるか

今の道具は習得一分、毎月三分。新しい道具は習得五分、毎月一分。二か月でどちらも七分になり、三か月で初めて二分浮く。これは試行の時計で比べた例である。手引きを探して読む時間を別に測ったときは、ジャーニーの費用も参照する。

## Lean で読むもの

- `Model.lean`：`Knowledge.Promotion.Claim.actions`・`Knowledge.Promotion.Claim`・`Knowledge.Promotion.Claim.cost`・`Knowledge.Promotion.Claim.Reversal`・`Knowledge.Promotion.Claim.Reversal.count`
- [リポジトリ](../../Development/Repository/repository.md)の `Deploy.lean`：`Repository.Live`
- [妥当性確認](../../Development/Validation/validation.md)の `Comparison.lean`：`Validation.Outcome`・`Validation.Outcome.Better`
- [ジャーニー](../Journey/journey.md)の `Cost.lean`：`Knowledge.Promotion.Journey.crossover`
