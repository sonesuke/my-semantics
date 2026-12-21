---
type: concept
title: README
description: 支出の表を作る例で、検討している人が目的と費用を確かめて使い始めるまでと、開発の手順を置かない理由を示す。
tags:
  - promotion
  - readme
sources:
  - resource: ./Model.lean
  - resource: ../LandingPage/Model.lean
  - resource: ../Journey/Model.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-21T11:08:00Z"
---

# README

[ランディングページ](../LandingPage/landing-page.md)から来た人は、CSV の明細を持っていて、毎月の支出の表を作りたい。README で「この形式の明細で試した人は表を作れた」と読み、続けて「習得五分、毎月一分。今の道具の習得一分、毎月三分と比べて三か月目から得になる」と読む。半年使うつもりなら使い始め、一度きりなら今の道具に留まる。

## なぜ開発の手順がないか

開発に加わる人はいない（開発は AI が担う）ので、ビルドの手順を書いても、検討している人の読む時間が増えるだけである。その時間は[ジャーニー](../Journey/journey.md)の習得の費用に入り、得になる月を遅らせる。

## 何回使う人に勧めるか

逆転する回数は、[主張](../Claim/claim.md)の比較相手と同じ人・同じ目的で測った記録から作る。README を探して読む時間を含めると、逆転は同じか遅くなる。どちらの数を載せるかは、まだ決めていない。

## Lean で読むもの

- `Model.lean`：`Knowledge.Promotion.Readme.Question.achievable`・`Knowledge.Promotion.Readme.Question.cost`・`Knowledge.Promotion.Readme.purpose`・`Knowledge.Promotion.Readme.reader`・`Knowledge.Promotion.Readme.Move.achievable`・`Knowledge.Promotion.Readme.Move.cost`・`Knowledge.Promotion.Readme.genre`・`Knowledge.Promotion.Readme.place`
- [ランディングページ](../LandingPage/landing-page.md)の `Model.lean`：`Knowledge.Promotion.Statement`・`Knowledge.Promotion.Focused`・`Knowledge.Promotion.LandingPage.place`
- [ジャーニー](../Journey/journey.md)の `Model.lean`：`Knowledge.Promotion.Route`
