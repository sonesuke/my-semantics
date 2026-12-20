---
type: concept
title: 書き手
description: 伝えたいことを、種類に従って、節の並びにする人。伝えたいことと従う種類は書き手の胸の内にあり、文書には節だけが現れる。
tags:
  - documentation
  - writer
sources:
  - resource: ./Model.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-11-29T00:00:00Z"
---

# 書き手

書き手（`Writer`）は、伝えたいことを、種類に従って、節の並びにする人。伝えたいこと（[内容](../Content/content.md)）と従う[文書の種類](../Document/Genre/genre.md)は書き手の胸の内にあり、[文書](../Document/document.md)には現れない。

## 書いた文書をどこから見直すか

伝えるつもりだった事柄が文書に現れているかを調べるなら `Writer.Faithful`、選んだ種類に沿って書けたかを調べるなら `Writer.Follows` を読む。どちらも書き手と文書を照らし合わせるので、入口は[情報伝達](../documentation.md)にある。

## Lean で読むもの

- `Model.lean`：`Writer`
- [情報伝達](../documentation.md)の `Model.lean`：`Writer.Faithful`・`Writer.Follows`
