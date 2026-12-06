---
type: concept
title: 開発者
description: これからソースを読む人。ルールとソースを読む費用は、開発者の頭の中のモデルで決まり、読まれるたびにかかる。承認者は開発者たちのゲートキーパーで、既定路線からの逸脱に理由を求める。見積もりを超えない PR を積み重ねれば、リポジトリは既定路線より悪くならない。リファクタリングは、要求の PR の区域の外の費用を下げ、以後の要求の PR の土台になる。
tags: [development, developer, cost, deviation, roi]
sources:
  - resource: ./Model.lean
  - resource: ../PullRequest/Approver.lean
  - resource: ./Deviation.lean
  - resource: ./Refactoring.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-23T00:00:00Z" }
---

# 開発者

開発者（`Developer`）は、これからソースを読む人。ルールとソース（コードとコメント）を読む費用は、開発者が払い、ソースが読まれるたびにかかる。承認者（[PR](../PullRequest/pull-request.md)）は、開発者たちのゲートキーパーで、PR の文書を一度読み、この変更を入れても開発者たちの読む費用が不当に増えないかを、開発者たちに代わって判断する。承認者自身も開発者の一人で、リポジトリのルールを知った上で PR の文書を読む（`PullRequest.ReadsAsApprover`）。Issue を書き、その構造を保つのは、別の役割の [Requestor](../Requestor/requestor.md) である。開発者は、Requestor が書いた Issue を読んで、PR を書く。

## 開発者が持つもの

| 持つもの | 意味 |
| --- | --- |
| ルールを覚える費用（`Developer.rule`） | ルールを頭の中のモデルに加える費用 |
| ルールを覚えた後のモデル（`Developer.learned`） | それらのルールを覚えた後の、[頭の中のモデル](../../Documentation/Reader/MentalModel/mental-model.md) |
| 見出しを読む費用（`Developer.heading`） | その頭の中のモデルで、ソースのブロックの見出し（名前と型と docstring）を読む費用 |
| 中身を読む費用（`Developer.body`） | その頭の中のモデルで、ソースのブロックの中身（本文のコードとコメント）を読む費用 |

ソースを読む費用（`Developer.source`）は、ソースの[ブロックの木](../../Documentation/Block/block.md)を読む費用（`Developer.blockCost`）の和である。見出しは必ず読み、見出しで止まれないときだけ中身と下のブロックも読む。よく構造化された読ませないブロックは、同じ見出しのどのブロックより、読む費用が大きくない（`Developer.blockCost_of_wellStructured`）。

費用の単位は何でもよいが、すべて同じ基準で測る。ルールを知っているかでソースの読みやすさが変わることを、読む前の頭の中のモデルで読む費用が変わる、という形で表す。

## ルールとソースの費用

ルールを増やすと、覚える費用は増え、ソースを読む費用は減る。その釣り合いを、和（`Artifact.ruleSourceCost`）で測る。区域（[成果物](../Artifact/artifact.md)）の外がある断面のままで、要求・振る舞い・ルールが同じものの中でソースの費用が最小のものを、区域の中でソースが最小（`Artifact.MinimalSource`）という。区域の外はその断面のまま比べるので、区域の外の汚れ（前からあるデッドコードなど）は、最小かどうかに関わらない。断面全体を区域にすれば、成果物全体でソースが最小であることになる（`Artifact.minimalSource_whole_iff`）。費用はどれも程度の段にあり（`NoWorse`、[規則の強さ](../../Discipline/discipline.md)）、比べるだけで線を引かない。

## 既定路線と逸脱

既定路線（`PullRequest.DefaultMinimalSource`）は、作った時点の成果物に Issue の変更要件をそのまま当て、Issue の区域（`Issue.zone`）の外は作った時点のままで、区域の中でソースが最小であるもの。PR が整えるのは変更の周り（区域の中）までで、区域の外の汚れに触れない PR は、見積もりが正確なら見積もりを超えない。PR の理由は、既定路線との差を正当化する。差（逸脱、`PullRequest.deviations`）は六つある。どれも逸脱＋理由の段の規則（`Admits`、[規則の強さ](../../Discipline/discipline.md)）で、逸脱は、満たさなかった規則に添えた理由の集まりである。逸脱は、理由（Justification）が必要な行為でしかない。

| 逸脱 | 読む理由 |
| --- | --- |
| 範囲を変えた | 範囲を変えた理由 |
| 確かめない部分がある | 確かめない理由 |
| 見積もりを超えた（`PullRequest.OverEstimate`） | 実装の理由 |
| ブランチの決まりから外れた（`PullRequest.BranchDeviation`、[リポジトリ](../Repository/repository.md)） | ブランチの逸脱の理由 |
| 理由つきの写しを入れた（`PullRequest.CopyDeviation`、[成果物](../Artifact/artifact.md)） | 写しを入れた、その時点の理由 |
| 区域の外に触れた（`PullRequest.OutOfZone`） | 区域の外に触れた理由 |

見積もりを超えることは、程度に線を引くのではなく、見積もりという基準と比べる（`NoWorseThan`）。その比較を逸脱の段に乗せ、見積もりに収まるか、超えてよい理由を持つ（`PullRequest.admits_estimate`）。

見積もりが正確（`PullRequest.EstimateAccurate`）とは、既定路線の費用が見積もりと一致すること。承認ではこれを判断する。

## ゲートキーパーとしての承認者

承認の費用（`PullRequest.approvalCost`）は、承認者が PR の文書を読む費用（[読者](../../Documentation/Reader/reader.md)の `Reader.totalCost`）。ブロックの木の費用は節を読む費用の和なので、逸脱があれば、逸脱の理由の節を読む費用が加わる（`PullRequest.Describes.approvalCost_of_deviation`）。

ROI（`PullRequest.roi`）は、承認者が一度払う費用（承認の費用）に対して、開発者たちが読むたびに減る費用を比べる。PR の価値 1 と、見積もりより減った費用を読まれる回数分だけ足したものを、承認の費用で割ったもの。価値を 1 に固定するのは、動かせると差の項を好きなだけ希薄にできるためである。見積もりを超えず、節が一つでもある PR の文書なら、ROI は正になる（`PullRequest.roi_pos`）。

## 積み重ね

見積もりが正確で見積もりを超えない PR は、既定路線より費用が大きくならない（`PullRequest.cost_le_default`）。既定路線は区域の中での最小なので、比べる相手も区域の外が作った時点のままのものである。範囲を変えて要求・振る舞い・ルールを見直せば、既定路線より小さくなることもある。そうした PR だけを積み重ねれば、どの時点でもリポジトリの費用は直前の PR の既定路線を超えない（`Repository.cost_le_default`）。

要求の PR の既定路線は、Issue の区域の外を作った時点のままにする。ソースの費用は区域の中と外の和に分かれる（`Artifact.sourceCost_split`）ので、要求の PR が下げられるのは区域の中の費用だけで、区域の外の費用を下げられるのはリファクタリング（下の「リファクタリング」）だけである。リファクタリングは、以後の要求の PR の土台になる。

- リファクタリングの区域が要求の Issue の区域に含まれ（`Map.Zone.Sub`）、リファクタリングの PR が自分の区域の外に触れなければ、その上での要求の PR の既定路線は、リファクタリングがなかった場合と変わらない（`PullRequest.defaultMinimalSource_iff_of_sub`）。要求の PR でもできたことだからである。
- 土台になるのは、要求の Issue の区域の外の費用を下げた分である。リファクタリングが区域の外のソースの費用を下げ、要求の PR の区域の中の組み替えが、リファクタリングの後の断面にも載せ替えられるなら、リファクタリングの後の既定路線の費用は、リファクタリングがなかった場合より大きくならない（`PullRequest.default_cost_le_of_refactoring`）。
- 載せ替えられることは仮定に置く。正しさは区域の中と外のコードの協調で決まり、区域の外を組み替えると、区域の中の組み替えがそのまま正しいとは限らないためである。

## リファクタリング

リファクタリングの Issue（[Issue](../Issue/issue.md)）に応える PR は、要件・振る舞い・ルールを変えず（`PullRequest.Keeps`）、区域のソースの費用（`Artifact.zoneSourceCost`）を作った時点より大きくしない（`PullRequest.ZoneNoWorse`）。この二つを満たして解決することを、リファクタリングする（`PullRequest.Refactors`）という。

- 縛りは条件の段にあり、破れば受け入れない（`PullRequest.not_resolves_of_not_keeps`）。解決すれば、要件・振る舞い・ルールは作った時点のままである（`PullRequest.keeps_of_refactoring`）。終わったかは程度の段にあり、線を引かず比べるだけである。
- ルールの変更は含めない。ルールを変えると、覚える費用もソースを読む費用も変わり、ソースの組み替えとは別の判断になるためである。
