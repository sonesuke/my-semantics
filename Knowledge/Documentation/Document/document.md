---
type: concept
title: 文書
description: 内容を、種類に従って、節の並びにしたもの。節は働き（読む人に対して果たすこと）と事柄と文体を持つ。
tags: [documentation, document, section]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-23T00:00:00Z" }
---

# 文書

文書（`Document`）は、内容を、種類に従って、節の並び（`Document.sections`）にしたもの。そうなっているかは、意味を保つ（`Document.Faithful`）と、種類に従う（`Document.Conforms`）で確かめる。

文書の部品は、何を伝えるかの[内容](./Content/content.md)、どう並べるかの[文書の種類](./Genre/genre.md)、どう書くかの[文体](./Style/style.md)の3つ。節は、内容の事柄に、種類の働きと文体を付けたもので、3つのどれにも属さない、文書そのものの部品である。

## 節

節（`Section`）は、[働き](./Genre/genre.md)と、伝える事柄と、文体を持つ。節が働きにふさわしい文体を取っていることを、`Section.Styled` という。

節をどの順に並べるかは、文書の種類が働きの並びとして持つ（`Genre.moves`）。節の並びが種類の並びに従う（`Document.Ordered`）とは、節の働きが種類の働きの並びの順に沿って並び、省いてはいけない働きの節をすべて含むこと。並びにない働きの節は置けない。働きは名前で比べる。

## 意味を保つ

意味を保つ（`Document.Faithful`）とは、内容のどの事柄も、どこかの節で、その書き方によって伝わり（`Section.Conveys`）、内容にない事柄を伝える節がないこと。必要な事柄の省略や、内容にないことの断定を防ぐ。

## 種類に従う

種類に従う（`Document.Conforms`）とは、節が種類の働きの並びに従い（`Document.Ordered`）、節をまたいだ文体がその種類の決まりを満たし、どの節も働きにふさわしい文体を取り、どの事柄も種類の方針どおり、その話題を置いてよい働きの節にあること。種類を知っている読者は、従っていない文書を読みにくく感じる（[読者](../Reader/reader.md)）。どこがどれだけ外れたかは数えない。
