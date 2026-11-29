---
type: concept
title: 内容
description: 何を伝えるか。伝えたい事柄の並び。どう並べるか、どう書くかとは独立に決まる。
tags: [documentation, content, topic]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-29T00:00:00Z" }
---

# 内容

内容（`Content`）は、何を伝えるか。伝えたい事柄（`Point`）の並びを持つ。事柄は、それぞれ読む人のどの問い（話題、`Topic`）に答えるかを持つ（`Point.topic`）。これは事柄そのものの性質で、書き手が持っていても読み手が持っていても変わらない。どの問いに答えが要るかは、読み手の[役割](../../Reader/Role/role.md)が決める。内容は、どう並べるか（[文書の種類](../../Document/Genre/genre.md)）、どう書くか（[文体](../../Document/Style/style.md)）とは独立に決まる。

内容は[書き手](../writer.md)の胸の内にあり、書き手がそれを節の並びにしたものが[文書](../../Document/document.md)である。
