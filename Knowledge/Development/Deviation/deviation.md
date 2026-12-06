---
type: concept
title: 既定路線と逸脱
description: 既定路線は、作った時点の成果物に Issue の変更要件をそのまま当て、区域の中でソースが最小にしたもの。PR の理由は、既定路線との差（逸脱）を正当化する。逸脱は PR・検証・リポジトリ・成果物・Issue から来る六つで、見積もりを超えない PR を積み重ねれば、リポジトリは既定路線より悪くならない。
tags: [development, deviation, cost]
sources:
  - resource: ./Model.lean
  - resource: ../PullRequest/Model.lean
  - resource: ../Repository/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-06T00:00:00Z" }
---

# 既定路線と逸脱

既定路線と逸脱は、変更の流れのすべてに横断的である。逸脱は PR・[検証](../Verification/verification.md)・[リポジトリ](../Repository/repository.md)・[成果物](../Artifact/artifact.md)・[Issue](../Issue/issue.md) から来る。費用は[開発者](../Developer/developer.md)のルールとソースの費用で測るが、使うだけで、依存は逸脱から開発者への一方向である。

## 既定路線と逸脱

既定路線（`PullRequest.DefaultMinimalSource`）は、作った時点の成果物に Issue の変更要件をそのまま当て、Issue の区域（`Issue.zone`）の外は作った時点のままで、区域の中でソースが最小（`Artifact.MinimalSource`、[開発者](../Developer/developer.md)）であるもの。PR が整えるのは変更の周り（区域の中）までで、区域の外の汚れに触れない PR は、見積もりが正確なら見積もりを超えない。PR の理由は、既定路線との差を正当化する。差（逸脱、`PullRequest.deviations`）は六つある。どれも逸脱＋理由の段の規則（`Admits`、[規則の強さ](../../Discipline/discipline.md)）で、逸脱は、満たさなかった規則に添えた理由の集まりである。逸脱は、理由（Justification）が必要な行為でしかない。

| 逸脱 | 読む理由 |
| --- | --- |
| 範囲を変えた（[PR](../PullRequest/pull-request.md)） | 範囲を変えた理由 |
| 確かめない部分がある（[検証](../Verification/verification.md)） | 確かめない理由 |
| 見積もりを超えた（`PullRequest.OverEstimate`） | 実装の理由 |
| ブランチの決まりから外れた（`PullRequest.BranchDeviation`、[リポジトリ](../Repository/repository.md)） | ブランチの逸脱の理由 |
| 理由つきの写しを入れた（`PullRequest.CopyDeviation`、[成果物](../Artifact/artifact.md)） | 写しを入れた、その時点の理由 |
| 区域の外に触れた（`PullRequest.OutOfZone`、[Issue](../Issue/issue.md)） | 区域の外に触れた理由 |

逸脱の個々の種類は、PR が何をしたかという PR の性質なので、PR の側に置く。ここに置くのは、既定路線と、逸脱を集めること・見積もりとの比較・積み重ねである。

見積もりを超えることは、程度に線を引くのではなく、見積もりという基準と比べる（`NoWorseThan`）。その比較を逸脱の段に乗せ、見積もりに収まるか、超えてよい理由を持つ（`PullRequest.admits_estimate`）。

見積もりが正確（`PullRequest.EstimateAccurate`）とは、既定路線の費用が見積もりと一致すること。承認ではこれを判断する。逸脱があれば、承認者が逸脱の理由の節を読む費用が、承認の費用に加わる（[開発者](../Developer/developer.md)の「ゲートキーパーとしての承認者」）。

## 積み重ね

見積もりが正確で見積もりを超えない PR は、既定路線より費用が大きくならない（`PullRequest.cost_le_default`）。既定路線は区域の中での最小なので、比べる相手も区域の外が作った時点のままのものである。範囲を変えて要求・振る舞い・ルールを見直せば、既定路線より小さくなることもある。そうした PR だけを積み重ねれば、どの時点でもリポジトリの費用は直前の PR の既定路線を超えない（`Repository.cost_le_default`）。

要求の PR の既定路線は、Issue の区域の外を作った時点のままにする。区域の外の費用を下げられるのは[リファクタリング](../Refactoring/refactoring.md)だけで、リファクタリングは、以後の要求の PR の土台になる。
