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

読者（`Reader`）は、ある[役割](../Role/role.md)で文書を読み、[頭の中のモデル](./MentalModel/mental-model.md)を作る人。何のために読み、何に答えが要るかは役割（期待）が持ち、読者は実際に読む人の側を持つ。

## 読者が持つもの

| 持つもの | 意味 |
| --- | --- |
| 役割（`Reader.role`） | 何のために読むか |
| 読む前のモデル（`Reader.initial`） | 読む前の頭の中のモデル |
| 読み終えたモデル（`Reader.reads`） | 文書を読み終えたとき、モデルがどうなり得るか。同じ文書から理解にも誤解にも進み得るので、関係にする |
| 見出し一つを読む費用（`Reader.headingCost`） | 時間・情報を探す・誤解を補う・同時に保持するなどの負担を、一つの物差しで測ったもの。常に正 |
| 本文一つを読む費用（`Reader.bodyCost`） | 同じ物差しで測った、本文を読む負担 |
| 知っている種類（`Reader.expects`） | 読者は知っている種類に、その働きの並びと文体を期待して読む |
| 種類に従っていないときの費用（`Reader.surprise`） | 知っている種類の文書が従っていないときにかかる |
| 知らない語一つあたりの費用（`Reader.lookup`） | 知らず、文書の中で導入もされていない語を調べる負担 |

## 読者について成り立つこと

書き手・文書と読者の間に成り立つ性質。詳しくは[情報伝達](../communication.md)で説明する。

| 性質 | 段 | 意味 |
| --- | --- | --- |
| 目的を果たせる（`Reader.Fulfills`） | 受け入れの条件 | 読み終えたモデルで、書き手の内容を理解し、役割の必要とする話題を網羅する |
| 種類の費用（`Reader.genreCost`） | コスト | 知っている種類の文書が従っていなければ `surprise` |
| 語彙の費用（`Reader.vocabularyCost`） | コスト | 知らず、導入もされていない語一つごとに `lookup` |
| 節を読む費用（`Reader.blockCost`） | コスト | 節を[ブロックの木](../../InformationArchitecture/Block/block.md)としてたどる費用（`Block.cost`）。見出しは必ず読み、見出しで止まれないときだけ本文と下の節も読む。常に正 |
| ブロックの木の費用（`Reader.treeCost`） | コスト | 文書の節を読む費用の和 |
| 読む費用（`Reader.totalCost`） | コスト | ブロックの木の費用＋種類の費用＋語彙の費用 |
