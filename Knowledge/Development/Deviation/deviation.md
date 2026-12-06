---
type: concept
title: 既定路線と逸脱
description: 既定路線は、作った時点の成果物に変更要件をそのまま当て、区域の中でソースが最小にしたもの。変更の理由は、既定路線との差（逸脱）を正当化する。PR に限らない変更一般の考え方として、抽象の変更の上で定め、PR はそれを使う。見積もりが正確で見積もりを超えない変更は、既定路線より費用が大きくならない。
tags: [development, deviation, cost]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-06T00:00:00Z" }
---

# 既定路線と逸脱

既定路線と逸脱は、PR に限らない、変更一般についての考え方である。そこで、PR ではなく、抽象の変更（`Change`）の上で定める。[PR](../PullRequest/pull-request.md) は変更の一つで、自分を変更として見て（`PullRequest.change`）、ここで定めたことを使う。依存は、PR から逸脱への一方向である。じゃんけんの手が、互いではなく「手」という抽象だけを使えば輪ができないのと同じで、逸脱が PR を知らなければ、PR やリポジトリが逸脱を使っても輪はできない。

費用は[開発者](../Developer/developer.md)のルールとソースの費用で測るが、使うだけで、依存は逸脱から開発者への一方向である。

## 変更が持つもの

| 持つもの | 意味 |
| --- | --- |
| 作った時点の成果物（`Change.base`） | 変更を当てる前の成果物 |
| 変更後の成果物（`Change.result`） | 変更を当てた後の成果物 |
| 当てる変更要件（`Change.request`） | 既定路線で当てる変更要件 |
| 区域（`Change.zone`） | 触れてよい場所 |
| 見積もり（`Change.estimate`） | 既定路線の費用の見積もり |
| 超えてよい理由（`Change.overrun`） | 費用が見積もりを超えてよい理由 |

## 既定路線

既定路線（`Change.DefaultMinimalSource`）は、作った時点の成果物に変更要件をそのまま当て、区域の外は作った時点のままで、区域の中でソースが最小（`Artifact.MinimalSource`、[開発者](../Developer/developer.md)）であるもの。区域の外の汚れ（前からあるデッドコードなど）は、既定路線でも残る。変更の理由は、既定路線との差を正当化する。差（逸脱）は、逸脱＋理由の段の規則（`Admits`、[規則の強さ](../../Discipline/discipline.md)）を満たさなかったことに添えた理由で、理由（Justification）が必要な行為でしかない。どんな逸脱があるかは、変更の側（PR なら [PR](../PullRequest/pull-request.md) の「既定路線と逸脱」）が決める。

## 見積もり

見積もりを超えること（`Change.OverEstimate`）は、程度に線を引くのではなく、見積もりという基準と比べる（`NoWorseThan`）。その比較を逸脱の段に乗せ、見積もりに収まるか、超えてよい理由を持つ（`Change.admits_estimate`）。

見積もりが正確（`Change.EstimateAccurate`）とは、既定路線の費用が見積もりと一致すること。承認ではこれを判断する。

## 積み重ね

見積もりが正確で見積もりを超えない変更は、既定路線より費用が大きくならない（`Change.cost_le_default`）。既定路線は区域の中での最小なので、比べる相手も区域の外が作った時点のままのものである。既定路線と違う変更要件を当てて要求・振る舞い・ルールを見直せば、既定路線より小さくなることもある。

作った時点の成果物の要件・振る舞い・ルールが同じで、区域の外で一致する二つの変更は、変更要件と区域が同じなら、既定路線が同じである（`Change.defaultMinimalSource_iff_of_sameOutside`）。[リファクタリング](../Refactoring/refactoring.md)が以後の要求の PR の土台になることは、これを使って示す。
