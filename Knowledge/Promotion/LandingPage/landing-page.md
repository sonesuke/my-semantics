---
type: concept
title: ランディングページ
description: 支出の表を作る例で、知った人が関係あるかを決め、関係ない人がここで離れるまでを示す。
tags:
  - promotion
  - landing-page
sources:
  - resource: ./Model.lean
  - resource: ../Claim/Model.lean
  - resource: ../../Documentation/Document/Genre/Model.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-21T11:08:00Z"
---

# ランディングページ

[支出を表にする例](../promotion.md)で、検索結果から来た人はまず「明細から毎月の支出の表を作る道具」と読み、次に「CSV の明細で試した人は表を作れた。PDF の明細で試した人は作れなかった」と読む。PDF の明細しか持たない人は、[README](../Readme/readme.md) を開かずにここで離れられる。

## 何を書かずに済ませるか

導入事例の数や開発の経緯は、「これは何か」にも「自分に関係あるか」にも答えないので書かない。どちらの[主張](../Claim/claim.md)も、それを支える試行の記録と組にして書く。まだ誰も試していない形式には支える記録がないので、合うとも向かないとも書けない。試していない形式の人は、README まで進んで確かめることになる。

## どこに載せるか

同じページでも、載せる[チャネル](../Channel/channel.md)によって届く人が違う。新しく来る人に届く場所に載せるなら、いちばん広い輪に出ている振る舞いから作った主張だけを使う。ページの種類は載せる場所を持たないので、載せる前にチャネルで照合する。

## まだ決めていないこと

ある記録がどの事柄を支えるかは、Lean では中身を置かず、読んで判断する。「CSV で作れた」記録に「PDF で作れた」を組にしても型の段では止まらないので、形式や結果を照らし合わせるのは、書いた文面を読む人に任されている。

## Lean で読むもの

- `Model.lean`：`Knowledge.Promotion.Claim.Supports`・`Knowledge.Promotion.Statement`・`Knowledge.Promotion.Statement.writer`・`Knowledge.Promotion.Focused`・`Knowledge.Promotion.LandingPage.Question.what`・`Knowledge.Promotion.LandingPage.Question.relevant`・`Knowledge.Promotion.LandingPage.purpose`・`Knowledge.Promotion.LandingPage.reader`・`Knowledge.Promotion.LandingPage.Move.what`・`Knowledge.Promotion.LandingPage.Move.relevant`・`Knowledge.Promotion.LandingPage.genre`・`Knowledge.Promotion.LandingPage.place`
- [主張](../Claim/claim.md)の `Model.lean`：`Knowledge.Promotion.Claim`
- [文書の種類](../../Documentation/Document/Genre/genre.md)の `Model.lean`：`Move`・`Genre`
