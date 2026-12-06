---
type: concept
title: 開発者
description: これからソースを読む人。ルールとソースを読む費用は、開発者の頭の中のモデルで決まり、読まれるたびにかかる。承認者は開発者たちのゲートキーパーで、既定路線からの逸脱に理由を求める。
tags: [development, developer, cost]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-06T00:00:00Z" }
---

# 開発者

開発者（`Developer`）は、これからソースを読む人。ルールとソース（コードとコメント）を読む費用は、開発者が払い、ソースが読まれるたびにかかる。承認者（[PR](../PullRequest/pull-request.md)）は、開発者たちのゲートキーパーで、PR の文書を一度読み、この変更を入れても開発者たちの読む費用が不当に増えないかを、開発者たちに代わって判断する。承認者自身も開発者の一人で、リポジトリのルールを知った上で PR の文書を読む。Issue を書き、その構造を保つのは、別の役割の [Requestor](../Requestor/requestor.md) である。開発者は、Requestor が書いた Issue を読んで、PR を書く。

## 開発者が持つもの

| 持つもの | 意味 |
| --- | --- |
| ルールを覚える費用（`Developer.rule`） | ルールを頭の中のモデルに加える費用 |
| ルールを覚えた後のモデル（`Developer.learned`） | それらのルールを覚えた後の、[頭の中のモデル](../../Documentation/Reader/MentalModel/mental-model.md) |
| 見出しを読む費用（`Developer.heading`） | その頭の中のモデルで、ソースのブロックの見出し（名前と型と docstring）を読む費用 |
| 中身を読む費用（`Developer.body`） | その頭の中のモデルで、ソースのブロックの中身（本文のコードとコメント）を読む費用 |

ソースを読む費用（`Developer.source`）は、ソースの[ブロックの木](../../InformationArchitecture/Block/block.md)を読む費用（`Developer.blockCost`）の和である。見出しは必ず読み、見出しで止まれないときだけ中身と下のブロックも読む。よく構造化された読ませないブロックは、同じ見出しのどのブロックより、読む費用が大きくない（`Developer.blockCost_of_wellStructured`）。

費用の単位は何でもよいが、すべて同じ基準で測る。ルールを知っているかでソースの読みやすさが変わることを、読む前の頭の中のモデルで読む費用が変わる、という形で表す。

## ルールとソースの費用

ルールを増やすと、覚える費用は増え（`Rule.cost_le_of_sublist`）、ソースを読む費用は減る（`Source.cost_le_of_subset`）。後者は、覚えたルールが増えれば見出しと中身を読む費用は大きくならない、という開発者の前提（`Developer.learned_helps`）から出る。ルールは、ソースを読む費用を下げるために置くからである。その釣り合いを、和（`Artifact.ruleSourceCost`）で測る。区域（[成果物](../Artifact/artifact.md)）の外がある断面のままで、要求・振る舞い・ルールが同じものの中でソースの費用が最小のものを、区域の中でソースが最小（`Artifact.MinimalSource`）という。区域の外はその断面のまま比べるので、区域の外の汚れ（前からあるデッドコードなど）は、最小かどうかに関わらない。断面全体を区域にすれば、成果物全体でソースが最小であることになる（`Artifact.minimalSource_whole_iff`）。費用はどれも程度の段にあり（`NoWorse`、[規則の強さ](../../Discipline/discipline.md)）、比べるだけで線を引かない。

## ゲートキーパーとしての承認者

承認者は、開発者たちのゲートキーパーである。承認者が一度払う承認の費用と、開発者たちが読むたびに減る費用を比べる ROI は、[PR](../PullRequest/pull-request.md)の承認者の節で述べる。

既定路線と逸脱、見積もりを超えない PR の積み重ねは、すべての活動に横断的なので、[既定路線と逸脱](../Deviation/deviation.md)で述べる。費用を下げる活動は[リファクタリング](../Refactoring/refactoring.md)で述べる。
