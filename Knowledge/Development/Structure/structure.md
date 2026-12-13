---
type: concept
title: 構造
description: よく構造化されていること（ファイルの中で、見出しで止まれる）と、よく地図になっていること（ファイルの並びで、名前で絞れ、兄弟の表だけを使う）。どちらも程度の問題で、成果物の性質として問う。
tags: [development, structure]
sources:
  - resource: ./Model.lean
  - resource: ../Artifact/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# 構造

ファイルまでは探す費用が、ファイルの中は読む費用が効き、両者はファイルでつながる。ファイルの中は[ブロックの木](../../InformationArchitecture/Block/block.md)、ファイルの並びは[地図](../../InformationArchitecture/Map/map.md)の性質を、[成果物](../Artifact/artifact.md)に当てはめる。

## Lean で読むもの

- よく構造化されていること：`Artifact.WellStructured`・`Artifact.DocumentsGuide`・`Artifact.documents_wellStructured`
- よく地図になっていること：`Artifact.placeAt`・`Artifact.pathOf`・`Artifact.uses`・`Place.kebab`・`Place.face`・`Artifact.WellMapped`

## 読ませるかと要約の受け持ち

| | 読ませるかを決めるもの | 要約を受け持つもの |
| --- | --- | --- |
| ドキュメント（md） | 書式の決まり：見出しは読ませる（`Artifact.DocumentsGuide`） | ファイルの説明（OKF の `description`） |

ソースの受け持ちは、[ソース](../Source/source.md)の「読ませるかと要約の受け持ち」にある。

## このリポジトリでの当てはめ

- フォルダの表（`Place.face`）は、`index.md`（OKF の仕様が入口と定める）と、フォルダの `Model.lean` と説明の md（このリポジトリの決まり）である。
- 使う（`Artifact.uses`）は、成果物が持つ参照の道（`Artifact.refs`）を地図で引いて求める。参照には Lean の import と md の `sources` が入り、md のリンクは入らない。
