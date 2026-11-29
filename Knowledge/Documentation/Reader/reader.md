---
type: concept
title: 読者
description: ある役割で文書を読み、頭の中にモデルを作る人。読み終えたモデルと、読む費用にかかわる性質（知っている種類、知らない語一つあたりの費用）を持つ。
tags: [documentation, reader]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-23T00:00:00Z" }
---

# 読者

読者（`Reader`）は、ある[役割](./Role/role.md)（`Reader.role`）で文書を読む人。何のために読み、何に答えが要るかは役割（期待）が持ち、読者は実際に読む人の側を持つ。

| 読者が持つもの | 意味 |
| --- | --- |
| 読む前のモデル（`Reader.initial`） | 読む前の[頭の中のモデル](./MentalModel/mental-model.md) |
| 読み終えたモデル（`Reader.reads`） | 文書を読み終えたとき、モデルがどうなり得るか。同じ文書から理解にも誤解にも進み得るので、関係にする |
| 読む基本の費用（`Reader.baseCost`） | 時間・情報を探す・誤解を補う・同時に保持するなどの負担を、一つの物差しで測ったもの |
| 知っている種類（`Reader.expects`）と、従っていないときの費用（`Reader.surprise`） | 読者は知っている種類に、その働きの並びと文体を期待して読む |
| 知らない語一つあたりの費用（`Reader.lookup`） | 知らず、文書の中で導入もされていない語を調べる負担 |

書き手・文書と読者の間に成り立つ性質（目的を果たせる、理解する、読む費用など）は、[情報伝達](../communication.md)で説明する。
