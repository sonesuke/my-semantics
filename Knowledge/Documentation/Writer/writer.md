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

書き手（`Writer`）は、伝えたいことを、種類に従って、節の並びにする人。伝えたいこと（[内容](../Content/content.md)）と従う[文書の種類](../Document/Genre/genre.md)は書き手の胸の内にあり、[文書](../Document/document.md)には現れない。

## Lean で読むもの

- `Model.lean`：`Writer`
- 書き手と文書の間の性質（`Writer.Faithful`・`Writer.Follows`）は、[情報伝達](../documentation.md)の `Model.lean` に置く。
