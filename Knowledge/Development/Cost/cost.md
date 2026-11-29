---
type: concept
title: 費用
description: 認知コストを一つの物差しで測り、既定路線からの逸脱に理由を求め、その分だけ承認の費用が上がる。見積もりを超えない PR を積み重ねれば、リポジトリは既定路線より悪くならない。
tags: [development, cost, deviation, approval, roi]
sources:
  - resource: ./Model.lean
  - resource: ../PullRequest/Approver.lean
  - resource: ../Justification/Deviation.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-23T00:00:00Z" }
---

# 費用

## 認知コスト

認知コスト（`CognitiveCost`）は、理解に要する費用を測る一つの物差しで、単位は何でもよいが、すべて同じ基準で測る。設計ルールを覚える費用と、ルールを知った上で実装を読む費用からなる。PR を読む費用は、承認者が PR の文書を読む費用として、読者の側で表す（下の「承認の費用と ROI」）。

ルールを増やすと、覚える費用は増え、実装を読む費用は減る。その釣り合いを、和（`Artifact.ruleImplementationCost`）で測る。要求・振る舞い・ルールが同じものの中で実装の費用が最小のものを、実装が最小（`Artifact.MinimalImplementation`）という。

## 既定路線と逸脱

既定路線（`PullRequest.DefaultMinimalImplementation`）は、作った時点の成果物に Issue の変更要件をそのまま当て、実装が最小であるもの。PR の理由は、既定路線との差を正当化する。差（逸脱、`PullRequest.deviations`）は三つある。

| 逸脱 | 読む理由 |
| --- | --- |
| 範囲を変えた | 範囲を変えた理由 |
| 確かめない部分がある | 確かめない理由 |
| 見積もりを超えた（`PullRequest.OverEstimate`） | 実装の理由 |

見積もりが正確（`PullRequest.EstimateAccurate`）とは、既定路線の費用が見積もりと一致すること。承認ではこれを判断する。

## 承認の費用と ROI

承認の費用（`PullRequest.approvalCost`）は、承認者が PR の文書を読む費用（[読者](../../Documentation/Reader/reader.md)の `Reader.totalCost`）。読む基本の費用は節ごとの費用の和なので、逸脱があれば、逸脱の理由の節を読む費用が加わる（`PullRequest.Describes.approvalCost_of_deviation`）。

ROI（`PullRequest.roi`）は、PR の価値 1 と、見積もりより減った費用を読まれる回数分だけ足したものを、承認の費用で割ったもの。価値を 1 に固定するのは、動かせると差の項を好きなだけ希薄にできるためである。見積もりを超えず、節が一つでもある PR の文書なら、ROI は正になる（`PullRequest.roi_pos`）。

## 積み重ね

見積もりが正確で見積もりを超えない PR は、既定路線より費用が大きくならない（`PullRequest.cost_le_default`）。範囲を変えて要求・振る舞い・ルールを見直せば、既定路線より小さくなることもある。そうした PR だけを積み重ねれば、どの時点でもリポジトリの費用は直前の PR の既定路線を超えない（`Repository.cost_le_default`）。
