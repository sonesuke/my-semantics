---
type: concept
title: プロモーション
description: まだ使っていない人との出会いを、その人の目的がかなうまでのジャーニーにつなぐ。
tags:
  - promotion
sources:
  - resource: ./Model.lean
  - resource: ../Documentation/Model.lean
generated:
  by: openai/gpt-6.3-astra
  at: "2026-12-20T10:30:00Z"
---

# プロモーション

たとえば、毎月の支出を表にまとめたい人が、検索結果で集計ツールを知る。紹介記事から対応するファイル形式を調べに行き、手引きを見て使い始める。集計結果を開いて初めて、欲しかった表ができたかが分かる。

## どこで時間を払うか

検索結果に形式を書けば、手元の明細を読み込めない人はそこで離れられる。一方、形式をすべて並べると、探していた形式を見つけにくくなるかもしれない。[読者が文書を読む負担](../Documentation/documentation.md)を時間に換算してから、[ジャーニー](./Journey/journey.md)で離れるまでの時間を比べる。換算の仕方は読者や計測の条件に合わせて決める。

## Lean で読むもの

- `Model.lean`：`Knowledge.Promotion.Stage`・`Knowledge.Promotion.Stage.rank`・`Knowledge.Promotion.Place`・`Knowledge.Promotion.Place.document`
- [情報伝達](../Documentation/documentation.md)の `Model.lean`：`Reader.totalCost`
