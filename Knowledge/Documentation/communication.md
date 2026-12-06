---
type: concept
title: 情報伝達
description: 書き手が内容を種類に従って節にし、役割を持つ読者がその節を読み取って頭の中にモデルを作る。満たさなければ reject すべき受け入れの条件と、受け入れた文書どうしを比べるコストの2段で捉える。
tags: [documentation, communication, faithful, cost]
sources:
  - resource: ./Model.lean
  - resource: ./Theorems.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-29T00:00:00Z" }
---

# 情報伝達

情報伝達としての文書は、[書き手](./Writer/writer.md)が内容を[文書の種類](./Document/Genre/genre.md)に従って節にし、[役割](./Reader/Role/role.md)を持つ[読者](./Reader/reader.md)がその節を読み取って[頭の中のモデル](./Reader/MentalModel/mental-model.md)を作るものである。[文書](./Document/document.md)は、その間にある実際に書かれたもの。

書き手・文書・読者の間に成り立つ性質は、2段に分かれる。

| 段 | 性質 | 満たさないとき |
| --- | --- | --- |
| 受け入れの条件 | 意味を保つ、目的を果たせる | 文書は reject される |
| コスト | 種類の費用、語彙の費用 | 受け入れた文書どうしを比べる材料になる |

受け入れの条件は条件の段（`Accepts`）に、コストは程度の段（`NoWorse`）にある（[規則の強さ](../Discipline/discipline.md)）。受け入れの条件は、理由を書いても通らない。どちらも、今は人が判定する（`DecidablePred` のインスタンスを持たない）。

性質は互いに独立している。たとえば、伝えることのないまま種類の様式どおりに平易な語で書いた文書は、コストは低くても、受け入れの条件を満たさない。

## 受け入れの条件

| 性質 | 意味 |
| --- | --- |
| 意味を保つ（`Writer.Faithful`） | 書き手の内容のどの事柄も、どこかの節の本文が述べ（`Section.States`）、内容にない事柄を述べる節がない。読み手によらず、文章そのものについて決まる |
| 目的を果たせる（`Reader.Fulfills`） | 読者が文書を読み終えたモデルで、書き手の内容を理解し（`MentalModel.Understands`）、その上で、そのモデルが役割の必要とする話題を網羅する（`Role.Fulfilled`）。理解しないまま、もともと知っていたことや誤解で目的を果たしても、文書が伝えたことにはならない |

2つを合わせて、受け入れられる（`Document.Acceptable`）という。

## 理解していることと、目的を果たせること

どちらも、頭の中のモデルについての性質である。

| 性質 | 意味 |
| --- | --- |
| 理解している（`MentalModel.Understands`） | モデルが、書き手の内容のどの事柄も持つ（`MentalModel.Holds`）。書き手が伝えたことを、自分のモデルの語彙や信念に対応づけるか、新しく加えられたとき |
| 目的を果たせる（`Role.Fulfilled`） | モデルが、役割の目的が必要とするどの話題（`Purpose.needs`）についても、その話題に答える事柄を持つ。役割が必要とする話題を網羅している |

理解すると、モデルに書き手の内容の事柄が加わる。受け入れの条件の「目的を果たせる」（`Reader.Fulfills`）は、そうして更新された同じモデルが、役割の必要とする話題を網羅することである。

## コスト

種類に従って書き、種類を期待して読むこと、読者が知っていそうな語で書き、語彙を広げながら読むことは、情報伝達のコストを下げる行為である。

| 対 | 書き手の行為 | 読者の側 | 費用 |
| --- | --- | --- | --- |
| 種類 | 種類に従って書く（`Writer.Follows`：書き手の種類の文書として出し、種類に従う） | 知っている種類を期待して読む（`Reader.expects`） | 種類の費用（`Reader.genreCost`）：知っている種類の文書が従っていなければ `surprise` |
| 語彙 | 読者が知っていそうな語で書き、新しい概念は語を導入して定義する | 語彙を広げながら読む | 語彙の費用（`Reader.vocabularyCost`）：知らず、導入もされていない語（`Document.unfamiliar`）一つごとに `lookup` |

読む費用（`Reader.totalCost`）は、ブロックの木の費用（`Reader.treeCost`：節を[ブロックの木](./Block/block.md)としてたどり、見出しで止まれるところで止まる費用の和）に、種類の費用と語彙の費用を加えたもの。PR の承認の費用は、承認者が PR の文書を読む費用として、これで表す（[PR](../Development/PullRequest/pull-request.md)）。どちらも受け入れられる文書のうち、読む費用が小さい方を優先する（`Reader.Prefers`）。

コストは程度の段にある（`NoWorse`、[規則の強さ](../Discipline/discipline.md)）。費用で比べるだけで、何以下なら受け入れる、という線は引かない。

## 定理

文書を書き換えたとき読む費用がどう変わるかを、定理として示す（Theorems.lean）。

- 種類に従う文書は、種類の費用がかからない（`Reader.genreCost_eq_zero_of_conforms`）。種類を期待する読者にとって、ほかが同じなら、種類に従う文書の方が安い（`Reader.totalCost_lt_of_conforms`）。
- 知らない語がない文書は、語彙の費用がかからない（`Reader.vocabularyCost_eq_zero`）。
- 専門用語で短く書いた文書は熟練者に、既知の言葉で長く書いた文書は初心者に安い（`Reader.cost_reverses`）。文書の短さだけから、読者を問わない優劣は決まらない。
