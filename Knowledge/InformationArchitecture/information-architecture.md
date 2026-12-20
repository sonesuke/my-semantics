---
type: concept
title: 情報アーキテクチャ
description: 情報をどう並べ、どう名前を付けるか。人が読むもの（ドキュメントもソースも）は、ファイルの中のブロックの木と、ファイルの並びの地図という二つの名前の木をなす。どちらも、名前が一段下を要約していれば中身を読まずに済み、その効き目を費用で測る。
tags:
  - information-architecture
  - block
  - map
sources:
  - resource: ./Model.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-06T00:00:00Z"
---

# 情報アーキテクチャ

情報アーキテクチャは、情報をどう並べ、どう名前を付けるかである。情報の中身は持たない。中身は、文書なら[内容](../Documentation/Content/content.md)、成果物なら事実（[成果物](../Development/Artifact/artifact.md)）が持つ。人が読むもの（ドキュメントもソースも）は、ファイルの中の[ブロックの木](./Block/block.md)と、ファイルの並びの[地図](./Map/map.md)という二つの名前の木をなし、両者はファイルでつながる。

## 二つの木の比べ方

|                                | ブロックの木           | 地図                         |
| ------------------------------ | ---------------------- | ---------------------------- |
| どこの形か                     | ファイルの中           | ファイルの並び               |
| 名前                           | 見出し                 | ディレクトリとファイルの名前 |
| 名前が一段下を要約しているとき | `Block.WellStructured` | `Map.WellMapped`             |
| 効き目を測る費用               | `Block.cost`           | `Map.Searcher.searchCost`    |

どちらも、文書（Documentation）とソース（Development）が使う土台である。文書の節はブロックの木（`Section`）で、成果物の断面は地図（`Artifact.map`）である。

## Lean で読むもの

- [ブロックの木](Block/block.md)の `Model.lean`：`Block`
- [地図](Map/map.md)の `Shape.lean`：`Map`
