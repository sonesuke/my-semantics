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

内容（`Content`）は、何を伝えるか。[書き手](../writer.md)の胸の内にあり、どう並べるか（[文書の種類](../../Document/Genre/genre.md)）、どう書くか（[文体](../../Document/Style/style.md)）とは独立に決まる。

## 内容が持つもの

| 持つもの | 意味 |
| --- | --- |
| 事柄（`Content.points`） | 伝えたい事柄（`Point`）の並び。結論、理由、条件、具体例など |

## 事柄が持つもの

| 持つもの | 意味 |
| --- | --- |
| 話題（`Point.topic`） | その事柄が、読む人のどの問い（`Topic`）に答えるか。事柄そのものの性質で、書き手が持っていても読み手が持っていても変わらない。どの問いに答えが要るかは、読み手の[役割](../../Reader/Role/role.md)が決める |
