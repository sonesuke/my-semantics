---
type: concept
title: 情報アーキテクチャ
description: 情報をどう並べ、どう名前を付けるか。人が読むもの（ドキュメントもソースも）は、ファイルの中のブロックの木と、ファイルの並びの地図という二つの名前の木をなす。どちらも、名前が一段下を要約していれば中身を読まずに済み、その効き目を費用で測る。
tags: [information-architecture, block, map]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-06T00:00:00Z" }
---

# 情報アーキテクチャ

情報アーキテクチャは、情報をどう並べ、どう名前を付けるかである。情報の中身（伝えたい事柄、置き場所が持つ事実）は持たない。中身は、文書なら[内容](../Documentation/Content/content.md)、成果物なら事実（[成果物](../Development/Artifact/artifact.md)）が持つ。

人が読むもの（ドキュメントもソースも）は、二つの名前の木をなし、両者はファイルでつながる。

| | [ブロックの木](./Block/block.md)（`Block`） | [地図](./Map/map.md)（`Map`） |
| --- | --- | --- |
| どこの形か | ファイルの中 | ファイルの並び |
| 名前 | 見出し | ディレクトリとファイルの名前 |
| 名前が一段下を要約しているとき | よく構造化されている（`Block.WellStructured`） | よく地図になっている（`Map.WellMapped`） |
| 効き目を測る費用 | 読む費用（`Block.cost`） | 探す費用（`Map.Searcher.searchCost`） |

- どちらも、名前が一段下を要約していれば、中身を読まずに済む。要約しているかは、一段下だけを相手にし、読む人によらない（`Block.Condenses`）。
- ルールではなく程度の問題で、外れても理由は要らない。その程度は、費用の差として表れる。
- 文書（Documentation）もソース（Development）も使う土台なので、どちらにも置かず、ここに置く。文書の節はブロックの木（`Section`）で、成果物の断面は地図（`Artifact.map`）である。
