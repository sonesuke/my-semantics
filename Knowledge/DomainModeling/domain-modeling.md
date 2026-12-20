---
type: concept
title: コンテキストと境界
description: 言葉を揃える規則が及ぶ範囲（コンテキスト）と、コンテキストを付けた語、コンテキストの中で揃っていること、コンテキストの間の境界（横・縦）を定め、ビジネスの言葉に寄せることを程度として述べる。
tags:
  - domain-modeling
  - context
  - boundary
  - word
sources:
  - resource: ./Model.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-06T00:00:00Z"
---

# コンテキストと境界

ドメインモデリングは、人と人、人と機械が同じ言葉で話すためにある。そのために、言葉を定義し（規則と測度は[規則の強さ](../Discipline/discipline.md)）、言葉を結んで振る舞いを説明する（定義と定理）。ここで扱うのは、言葉を揃える規則がどこまで及ぶか（コンテキスト）と、コンテキストの間をどう結ぶか（境界）である。

## 横の境界と縦の境界の比べ方

|              | 横の境界                                      | 縦の境界                                                     |
| ------------ | --------------------------------------------- | ------------------------------------------------------------ |
| 何と何の間か | 対等なコンテキストどうし                      | 上のコンテキストと、それを実現する下のコンテキスト           |
| 結び方       | 同じものを指す語を対応させる（`Translation`） | 見出しを上の言葉、中身を下の言葉で書く（`Context.Realizes`） |

## 用語の境界を文書とソースでどう扱うか

- 揃えることの中身は、文体の `Word.Aligned`（[文体](../Documentation/Document/Style/style.md)）に一度だけ置き、段は範囲で変える。文書の中では言い直さない（`Diction.NoRephrasing`）を文書の種類が持ち、コンテキストの中で揃っていることは程度にする。
- 縦の境界は、[ブロック](../InformationArchitecture/Block/block.md)の見出しと中身の言葉として結ぶ。語の取り出し方は、人が読むものの種類が決める。文書の節では見出しの文字列（`Section.headingWords`）と文体の言葉遣い（`Diction.words`）、ソースでは見出しの語（`Source.Heading.words`）と中身の語（`Source.Body.words`）から取り出す。
- ビジネスの言葉に寄せることは、上のコンテキストの語彙を持つ読者の読む費用（[情報伝達](../Documentation/documentation.md)）で比べる。下の言葉で書くほかない中身は、見出しを上の言葉にしたブロックに収めれば、見出しで止まれる（`Block.cost_of_wellStructured`）。

## まだ扱っていないこと

今の語彙の費用は、見出しで止まって読まなかった本文の語も数える。

## 実例

縦の境界の実例は、[このモデルと GitHub](../Development/GitHub/github.md)である。

## Lean で読むもの

- `Model.lean`：`Context`・`Context.words`・`Term`・`Context.Aligned`・`Term.SameAs`・`Translation`・`Context.Realizes`・`Context.RealizesIn`・`Context.Fluent`
