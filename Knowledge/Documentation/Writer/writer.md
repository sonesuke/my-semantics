---
type: concept
title: 書き手
description: 伝えたいことを、種類に従って、節の並びにする人。伝えたいことと従う種類は書き手の胸の内にあり、文書には節だけが現れる。
tags: [documentation, writer]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-29T00:00:00Z" }
---

# 書き手

書き手（`Writer`）は、伝えたいことを、種類に従って、節の並びにする人。

## 書き手が持つもの

どちらも書き手の胸の内にあり、[文書](../Document/document.md)には現れない。文書に現れるのは、どの種類の文書かと、節（見出しと本文と下の節）だけである。

| 持つもの | 意味 |
| --- | --- |
| 内容（`Writer.content`） | 伝えたいこと。事柄の並び（[内容](../Content/content.md)） |
| 種類（`Writer.genre`） | 従う[文書の種類](../Document/Genre/genre.md) |

## 書き手が満たすこと

書き手と文書の間に成り立つ性質。詳しくは[情報伝達](../documentation.md)で説明する。

| 性質 | 段 | 意味 |
| --- | --- | --- |
| 意味を保つ（`Writer.Faithful`） | 受け入れの条件 | 内容のどの事柄も、どこかの節の本文が述べ、内容にない事柄を述べる節がない |
| 種類に従って書く（`Writer.Follows`） | コスト | 書き手の種類の文書として出し、種類に従う（`Document.Conforms`） |
| 読者が知っていそうな語で書く | コスト | 知らず、導入もされていない語（`Document.unfamiliar`）を減らす。新しい概念は、語を導入して定義する |
