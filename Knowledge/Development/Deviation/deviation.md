---
type: concept
title: 既定路線と逸脱
description: 既定路線は、変更要件をそのまま当て、区域の中でソースを最小にしたもの。変更の理由は、そこからの差（逸脱）を正当化する。PR に限らない抽象の変更の上で定め、PR はそれを使う。
tags: [development, deviation, cost]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-06T00:00:00Z" }
---

# 既定路線と逸脱

既定路線と逸脱は、PR に限らない、変更一般についての考え方である。そこで、PR ではなく、抽象の変更（`Change`）の上で定める。[PR](../PullRequest/pull-request.md) は変更の一つで、自分を変更として見て（`PullRequest.change`）、ここで定めたことを使う。費用は[開発者](../Developer/developer.md)のルールとソースの費用で測る。

## Lean で読むもの

`Model.lean` に、次の順で置いている。

- 変更：`Change`
- 既定路線と見積もり：`Change.DefaultMinimalSource`・`Change.EstimateAccurate`・`Change.OverEstimate`・`Change.admits_estimate`
- 積み重ね：`Change.cost_le_default`・`Change.outsideSources_eq_of_default`・`Change.defaultMinimalSource_iff_of_sameOutside`

## 依存の向き

依存は、PR から逸脱への一方向である。じゃんけんの手が、互いではなく「手」という抽象だけを使えば輪ができないのと同じで、逸脱が PR を知らなければ、PR やリポジトリが逸脱を使っても輪はできない。

## ほかとのつながり

- どんな逸脱があるか（範囲・検証・見積もり・ブランチ・写し・区域）と、それを集めること（`PullRequest.deviations`）は、PR の側が決める（[PR](../PullRequest/pull-request.md) の「既定路線と逸脱」）。
- 逸脱は、逸脱＋理由の段の規則（`Admits`、[規則の強さ](../../Discipline/discipline.md)）を満たさなかったことに添えた[理由](../../Discipline/Justification/justification.md)である。
- 見積もりを超えない PR を積み重ねれば、リポジトリの費用は直前の PR の既定路線を超えない（`Repository.cost_le_default`、[リポジトリ](../Repository/repository.md)）。
- [リファクタリング](../Refactoring/refactoring.md)が以後の要求の PR の土台になることは、既定路線の定理を使って示す。
