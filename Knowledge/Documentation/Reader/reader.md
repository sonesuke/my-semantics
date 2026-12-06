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

読者（`Reader`）は、ある[役割](../Role/role.md)で文書を読み、[頭の中のモデル](./MentalModel/mental-model.md)を作る人。何のために読み、何に答えが要るかは役割（期待）が持ち、読者は実際に読む人の側（読む前と読み終えたモデル、読む費用）を持つ。

## Lean で読むもの

- `Model.lean`：`Reader`・`Reader.blockCost`・`Reader.blockCost_pos`・`Reader.blockCost_of_wellStructured`・`Reader.treeCost`・`Reader.blockCost_le_treeCost`
- 書き手・文書と読者の間の性質（`Reader.Fulfills`・`Reader.genreCost`・`Reader.vocabularyCost`・`Reader.totalCost`）は、[情報伝達](../documentation.md)の `Model.lean` に置く。

## ほかとのつながり

節を読む費用は、節を[ブロックの木](../../InformationArchitecture/Block/block.md)としてたどる費用（`Block.cost`）を、読者の見出しと本文の費用で測ったものである。
