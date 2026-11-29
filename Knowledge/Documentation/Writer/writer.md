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

書き手（`Writer`）は、伝えたいこと（[内容](./Content/content.md)、`Writer.content`）を、従う[文書の種類](../Document/Genre/genre.md)（`Writer.genre`）に従って、節の並びにする。伝えたいことと従う種類は書き手の胸の内にあり、[文書](../Document/document.md)に実際に現れるのは、どの種類の文書かと、節（見出しと本文）だけである。

書き手と文書・読者の間に成り立つ性質（意味を保つ、種類に従って書く、など）は、[情報伝達](../communication.md)で説明する。
