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

## Lean で読むもの

- `Model.lean`：`MentalModel`・`MentalModel.Knows`
- モデルについての性質（`MentalModel.Holds`・`MentalModel.Understands`・`Role.Fulfilled`）は、[情報伝達](../../documentation.md)の `Model.lean` に置く。

## ほかとのつながり

読む前のモデルが知らず、文書の中で導入もされていない語は、語彙の費用になる。目的を果たせるかは、[役割](../../Role/role.md)の必要とする話題で決まる。
