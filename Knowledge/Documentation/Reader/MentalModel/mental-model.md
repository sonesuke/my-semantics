---
type: concept
title: 頭の中のモデル
description: 読み手が節を読み取って、頭の中に作るモデル。語を知っているかと、事柄を持つかで捉える。
tags: [documentation, mental-model, reader]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-29T00:00:00Z" }
---

# 頭の中のモデル

頭の中のモデル（`MentalModel`）は、[読者](../reader.md)が節を読み取って、頭の中に作るもの。誤解している状態も含む。中身は置かず、何を知っているか、何を持っているかで捉える。

## モデルについて言えること

| 性質 | 意味 |
| --- | --- |
| 語を知っている（`MentalModel.Knows`） | 語に対応する概念を持つ。読む前のモデルが知らず、文書の中で導入もされていない語（`Document.unfamiliar`）は、一つごとに語彙の費用がかかる |
| 事柄を持つ（`MentalModel.Holds`） | 事柄が頭の中にある |

## モデルが満たすこと

| 性質 | 意味 |
| --- | --- |
| 理解している（`MentalModel.Understands`） | 書き手の内容のどの事柄も持つ。書き手が伝えたことを、自分のモデルの語彙や信念に対応づけるか、新しく加えられたとき |
| 目的を果たせる（`Role.Fulfilled`） | [役割](../../Role/role.md)の必要とする話題を網羅している |

詳しくは[情報伝達](../../communication.md)で説明する。
