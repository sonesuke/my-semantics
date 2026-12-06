---
type: concept
title: 文書
description: 書き手と読者の間にある、実際に書かれたもの。どの種類の文書かと、節（見出しと本文と下の節）の並びだけを持つ。どの働きの節か・どう書かれているか・何を述べているかは、節から読み取る。
tags: [documentation, document, section]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-06T00:00:00Z" }
---

# 文書

文書（`Document`）は、[書き手](../Writer/writer.md)と[読者](../Reader/reader.md)の間にある、実際に書かれたもの。伝えたい内容は書き手の胸の内にあり、文書には現れない。文書にあるのは、どの[文書の種類](./Genre/genre.md)の文書かと、節（見出しと本文と下の節）だけで、ほかのことは節から読み取る。

## Lean で読むもの

`Model.lean` に、次の順で置いている。

- 節：`Body`・`Section`・`Section.headingWords`・`Section.style`・`Section.States`・`Section.Indicates`
- 文書：`Document`・`Document.Ordered`・`Document.Styled`・`Document.Placed`・`Document.Conforms`

## ほかとのつながり

- 節は、見出しが文字列で、中身が本文の[ブロック](../../InformationArchitecture/Block/block.md)である（`Section`）。見出し・本文・読ませるか・下の節は、ブロックの木の側で定める。種類と、事柄を述べること（`Section.States`）は、ブロックの木の側でなく、文書の側に置く。
- どう書かれているかは本文の[文体](./Style/style.md)から、どの働きの節かは見出しから読み取る。
- 種類に従うこと（`Document.Conforms`）は、満たさなければ reject される条件ではなく、コストを下げる行為である（[情報伝達](../documentation.md)）。
