---
type: concept
title: 内容
description: 何を伝えるか。伝えたい事柄の並び。どう並べるか、どう書くかとは独立に決まる。
tags:
  - documentation
  - content
  - topic
sources:
  - resource: ./Model.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-11-29T00:00:00Z"
---

# 内容

内容（`Content`）は、何を伝えるか。[書き手](../Writer/writer.md)の胸の内にあり、どう並べるか（[文書の種類](../Document/Genre/genre.md)）、どう書くか（[文体](../Document/Style/style.md)）とは独立に決まる。

## 伝えたい事柄は誰の問いに答えるか

事柄は、どの問いに答えるかを持つ（`Point.topic`）。どの問いに答えが要るかは、読み手の[役割](../Role/role.md)が決める。

## Lean で読むもの

- `Model.lean`：`Point`・`Point.topic`・`Content`
