---
type: concept
title: 役割
description: 読み手に期待される、何のために読み、何に答えが要るか。承認者など。文書の種類と同じく期待の側にあり、実際に読む人とは別のもの。
tags: [documentation, role, purpose, topic]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-29T00:00:00Z" }
---

# 役割

役割（`Role`）は、読み手に期待される目的（`Role.purposes`）と、何をもって目的に十分に応答できたとするか（`Role.sufficient`）を持つ。承認者という役割は、何のために読み、何に答えが要るかという期待で、実際に読む人の頭の中や費用（[読者](../reader.md)）とは別のもの。[文書の種類](../../Document/Genre/genre.md)が文書への期待であるのと同じく、役割は読み手への期待である。

頭の中のモデルが、すべての目的について十分に応答できるとき、目的を果たせる（`Role.Fulfilled`）という。判定は目的の範囲に限る。書き手が伝えたことを取り込む、理解している（`MentalModel.Understands`、[情報伝達](../../communication.md)）とは別のものである。

## 話題

話題（`Topic`）は、読む人が答えを知りたい問い。どの問いに答えが要るかは目的が決める（`Purpose.Needs`）。書き手は、内容の事柄がどの問いに答えるかを決め（[内容](../../Writer/Content/content.md)）、種類の働きは、どの問いに答える節かを持つ（`Move.answers`）。役割の問いが、働きを通して節につながる形になる。

役割のどの目的についても、それが求める話題の事柄が内容にあるとき、内容が役割に足りる（`Role.Serves`）という。求める話題の事柄がなければ、どう並べてどう書いても、その目的は果たせない。
