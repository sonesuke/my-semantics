---
type: concept
title: ソース
description: 人と機械の両方が読む、宣言のブロックの木。成果物の断面の地図の葉の一つで、宣言の形が中身を読ませるかを決める。ドキュメントでもソースでもないファイルは、それ以外のファイルとして並べる。
tags:
  - development
  - source
sources:
  - resource: ./Model.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-13T00:00:00Z"
---

# ソース

ソース（`Source`）は、[成果物](../Artifact/artifact.md)の断面の地図の葉（置き場所）の一つである。人には宣言の[ブロックの木](../../InformationArchitecture/Block/block.md)として、機械には実行するコードとして読まれる。

## 読ませるかと要約の受け持ち

|        | 読ませるかを決めるもの                                                                            | 要約を受け持つもの                   |
| ------ | ------------------------------------------------------------------------------------------------- | ------------------------------------ |
| ソース | 宣言の形（`Source.Form.intent`）。主張（`theorem`）は主張で、定義（`def`）は docstring で止まれる | 宣言の見出し（名前と型と docstring） |

ドキュメント（md）の受け持ちは、[成果物](../Artifact/artifact.md)の `Artifact.DocumentsGuide` にある。

## 成果物の中での置き場所と読む費用

- ソースは、ドキュメント・それ以外のファイルと並んで、成果物の置き場所（`Place`）になる（[成果物](../Artifact/artifact.md)）。
- ソースを読む費用は、[開発者](../Developer/developer.md)が持つ。

## Lean で読むもの

- `Model.lean`：`Implementation`・`Comment`・`Source.Form`・`Source.Form.intent`・`Source.Heading`・`Source.Body`・`Source.Block`・`Source.Block.Formed`・`Source`・`Source.code`・`Source.comments`・`Config`・`Media`・`Other`
