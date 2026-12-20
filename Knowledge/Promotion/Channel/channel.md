---
type: concept
title: チャネル
description: 明細の取り込みを知らせる例で、届く人と提供先の輪を照らし、掲載を取り消した後に何が残るかを追う。
tags:
  - promotion
  - channel
sources:
  - resource: ./Model.lean
  - resource: ./Notice.lean
  - resource: ../../Development/Repository/Deploy.lean
  - resource: ../../Development/Validation/Comparison.lean
generated:
  by: openai/gpt-6.3-astra
  at: "2026-12-20T10:37:08Z"
---

# チャネル

[支出を表にする例](../promotion.md)で、新しい明細形式を試している十人に案内を出す。十人だけが読める場所でも、招待した一人がまだ使っていなければ、その人が今日使い始めて取り込めるかを調べる。告知の人数から[デプロイ](../../Development/Repository/repository.md)の輪は決められない。

## 「取り込んで表にできる」と一緒に言えるか

取り込みと表の作成の両方を根拠にするなら、片方ずつ別の輪で使えても、一人で手順を終えられるとは言えない。どの振る舞いから文面を導けるかを先に調べ、その組をチャネルで照合する。いちばん広い輪の番号には一般提供先を指定する。試験提供しかしていない時点で、履歴中の最大の番号を使うと、試験提供を一般提供と取り違える。

[妥当性確認](../../Development/Validation/validation.md)で支出の表を作れた人が十人の中にいれば、その一人について照合できる。残る九人の達成まで確かめたことにはならない。

## 取り下げてからもう一度知らせるとき

掲載中に手引きを保存した人には、取り下げた後も古い操作が伝わっている。同じ案内を再掲するなら、取り下げより前の試しは使えない。文面の主張を変えるなら、新しい内容について改めて狭く始める。

## Lean で読むもの

- `Model.lean`：`Knowledge.Promotion.Recipient`・`Knowledge.Promotion.Channel`・`Knowledge.Promotion.Channel.Reaches`・`Knowledge.Promotion.Recipient.destination`・`Knowledge.Promotion.Channel.CanAnnounce`・`Knowledge.Promotion.Channel.Matches`
- `Notice.lean`：`Knowledge.Promotion.Notice`・`Knowledge.Promotion.Notice.LiveAt`・`Knowledge.Promotion.Notice.Informed`・`Knowledge.Promotion.Notice.TriedNarrower`・`Knowledge.Promotion.Notice.Staged`
- [リポジトリ](../../Development/Repository/repository.md)の `Deploy.lean`：`Repository.LiveAt`・`Repository.Exposed`・`Repository.Staged`
- [妥当性確認](../../Development/Validation/validation.md)の `Comparison.lean`：`Validation.Outcome`
