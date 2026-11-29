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

頭の中のモデル（`MentalModel`）は、[読者](../reader.md)が節を読み取って、頭の中に作るもの。誤解している状態も含む。中身は置かず、語を知っているか（`MentalModel.Knows`）と、事柄を持つか（`MentalModel.Holds`）で捉える。

読む前のモデルが知らず、文書の中で導入もされていない語（`Document.unfamiliar`）があれば、一つごとに調べる費用がかかる（[情報伝達](../../communication.md)）。新しい概念なら、新しい語を導入して定義すればよい。

モデルが事柄を持つ（`MentalModel.Holds`）かどうかで、読み手が書き手の内容を理解しているかを表す（`MentalModel.Understands`）。モデルが[役割](../Role/role.md)の必要とする話題を網羅していれば、目的を果たせる（`Role.Fulfilled`）。
