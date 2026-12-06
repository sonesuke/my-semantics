---
type: concept
title: 情報伝達
description: 書き手が内容を種類に従って節にし、役割を持つ読者がその節を読み取って頭の中にモデルを作る。満たさなければ reject すべき受け入れの条件と、受け入れた文書どうしを比べるコストの2段で捉える。
tags: [documentation, communication, faithful, cost]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-29T00:00:00Z" }
---

# 情報伝達

情報伝達としての文書は、[書き手](./Writer/writer.md)が内容を[文書の種類](./Document/Genre/genre.md)に従って節にし、[役割](./Role/role.md)を持つ[読者](./Reader/reader.md)がその節を読み取って[頭の中のモデル](./Reader/MentalModel/mental-model.md)を作るものである。[文書](./Document/document.md)は、その間にある実際に書かれたもの。書き手・文書・読者の間に成り立つ性質は、受け入れの条件（`Accepts`）とコスト（`NoWorse`）の2段に分かれる（[規則の強さ](../Discipline/discipline.md)）。

## Lean で読むもの

`Model.lean` に、次の順で置いている。

- 理解する：`MentalModel.Understands`・`Role.Fulfilled`
- 受け入れの条件：`Writer.Faithful`・`Reader.Fulfills`・`Document.Acceptable`
- コスト：`Writer.Follows`・`Reader.genreCost`・`Document.unfamiliar`・`Reader.vocabularyCost`・`Reader.totalCost`・`Reader.Prefers`
- 読む費用についての定理：`Reader.genreCost_eq_zero_of_conforms`・`Reader.totalCost_lt_of_conforms`・`Reader.vocabularyCost_eq_zero`・`Reader.cost_reverses` など

## 性質どうしの関係

- 性質は互いに独立している。たとえば、伝えることのないまま種類の様式どおりに平易な語で書いた文書は、コストは低くても、受け入れの条件を満たさない。
- 書き手の行為と読者の側は、対になる。種類に従って書くこと（`Writer.Follows`）には、知っている種類を期待して読むこと（`Reader.expects`）が、読者が知っていそうな語で書くことには、語彙を広げながら読むことが対応する。
- どの性質も、今は人が判定する（`DecidablePred` のインスタンスを持たない）。
- 読む費用（`Reader.totalCost`）の土台は、節を[ブロックの木](../InformationArchitecture/Block/block.md)としてたどる費用である。PR の承認の費用は、承認者が PR の文書を読む費用として、これで表す（[PR](../Development/PullRequest/pull-request.md)）。
