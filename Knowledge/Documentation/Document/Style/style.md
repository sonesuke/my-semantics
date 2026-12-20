---
type: concept
title: 文体
description: 節の本文がどう書かれているか。本文の形（箇条書き、表など）と、節全体の言葉遣い（どの語を選ぶか）と、文ごとの組み立て（文をどう作るか）からなる。
tags:
  - documentation
  - style
  - format
  - diction
  - construction
sources:
  - resource: ./Model.lean
  - resource: ./Format.lean
  - resource: ./Diction.lean
  - resource: ./Construction.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-06T00:00:00Z"
---

# 文体

文体（`Style`）は、節の本文がどう書かれているか。本文の形・節全体の言葉遣い・文の組み立ての並びを束ねたもので、どれも本文から読み取れる（`Section.style`、[文書](../document.md)）。

## 語の選び方や文の組み立ては誰の負担になるか

- 言葉遣いと文の組み立てを分けるのは、読者の別々の負担に関わるためである。言葉遣いは、読者が知らない語を調べる負担（語彙の費用、[情報伝達](../../documentation.md)）に、文の組み立ては、文を頭に保持する負担（文の長さなど）に関わる。
- 語が揃っている（`Word.Aligned`）は範囲を引数に取るので、文書より広い範囲（コンテキスト、[コンテキストと境界](../../../DomainModeling/domain-modeling.md)）でも同じ中身で言葉を揃えられる。
- 未知の語を、読者が知っている言葉による説明に置き換えると、語を調べる負担は減るが、読む時間は増える。どちらがよいかは読者で決まる（`Reader.cost_reverses`）。
- 働きが節ごとに取るべき文体を、文書の種類が節をまたいで取るべき文体を、これらの性質で定める（[文書の種類](../Genre/genre.md)）。

## まだ決めていないこと

形・言葉遣い・文の組み立ての性質の多くは、中身を定めておらず、名前と意味だけを置いている。

## Lean で読むもの

- `Model.lean`：`Style`
- `Format.lean`：`Format`・`Format.Bulleted`・`Format.Tabular`・`Format.ShortCells`・`Format.TablePerItem`・`Format.SectionPerItem`
- `Diction.lean`：`Word`・`Word.Synonym`・`Word.Aligned`・`Diction`・`Diction.words`・`Diction.introduces`・`Diction.Concrete`・`Diction.NoNewWords`・`Diction.NoRephrasing`
- `Construction.lean`：`Construction`・`Constructions`・`Constructions.Assertive`・`Constructions.Connective`・`Constructions.Requesting`・`Constructions.YesNo`
