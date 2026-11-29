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

役割（`Role`）は、読み手に期待される、何のために読み、何に答えが要るか。たとえば PR の文書の承認者（[PR](../../../Development/PullRequest/pull-request.md)）。[文書の種類](../../Document/Genre/genre.md)が文書への期待であるのと同じく、役割は読み手への期待で、実際に読む人の頭の中や費用（[読者](../reader.md)）とは別のもの。

## 役割が持つもの

| 持つもの | 意味 |
| --- | --- |
| 目的（`Role.purposes`） | 読後にできるようになってほしいこと。空でない |

## 目的が持つもの

| 持つもの | 意味 |
| --- | --- |
| 必要とする話題（`Purpose.needs`） | 目的を果たすのに答えが要る問い（話題、`Topic`） |

話題は、読む人が答えを知りたい問い。事柄は、どの問いに答えるかを持ち（`Point.topic`、[内容](../../Writer/Content/content.md)）、種類の働きは、どの問いに答える節かを持つ（`Move.answers`）。役割の問いが、働きを通して節につながる。

## 役割が求めること

| 性質 | 意味 |
| --- | --- |
| 目的を果たせる（`Role.Fulfilled`） | 頭の中のモデルが、目的が必要とするどの話題についても、その話題に答える事柄を持つ。役割が必要とする話題を、モデルが網羅している |
