---
type: concept
title: 作業の記録
description: リポジトリの作業を測るための記録。仕事の一片ごとの役割・モデル・時刻・結果と、時刻つきの出来事と、任免を変えた時点を、リポジトリの外に持つ。
tags:
  - development
  - activity
  - measurement
sources:
  - resource: ./Model.lean
  - resource: ../Repository/Model.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-21T00:00:00Z"
---

# 作業の記録

[リポジトリ](../Repository/repository.md)の出来事は順番だけで並び、時刻を持たない。[開発者](../Developer/developer.md)は読む費用の関数で、どのモデルで動いたかも持たない。作業の記録（`Activity.Log`）は、リポジトリのオーナーがモデル・役割・時間帯ごとに比べるための土台である。実装を動かして仕様と照らす[観測](../Observation/observation.md)とは別のもので、こちらはリポジトリの作業を観測する。

## リポジトリとの関係

ID で指す先の並び（承認の記録・デプロイの記録・ブランチの履歴）は、どれもリポジトリが古い順に持つ並びである。記録を測るときは、承認者（[PR](../PullRequestApprover/pull-request-approver.md)・[デプロイ](../DeployApprover/deploy-approver.md)）の判断の結果を、これらの並びから ID でたどる。

## まだ決めていないこと

- 記録から何を測るか（リードタイム、待ち、ボトルネック）は、ここでは定めない。
- 記録をどう集めるかの仕組みは持たない。
- 審査者とリポジトリ報告者は、役割の名前だけを持つ。役割の中身は、それぞれの概念で定める。
- 時刻の前後の食い違いや、任免と仕事をしたモデルの食い違いを、記録の決まりとして退けるかは、測るものを定めるときに決める。

## Lean で読むもの

- `Model.lean`：`Activity.Time`・`Activity.Role`・`Activity.Model`・`Activity.Ref`・`Activity.Ids`・`Activity.Ref.Resolves`・`Activity.Outcome`・`Activity.Verdict`・`Activity.Event.Kind`・`Activity.Event.Kind.refs`・`Activity.Event`・`Activity.Work`・`Activity.Work.refs`・`Activity.Appointment`・`Activity.Log`・`Activity.Log.Linked`
- [リポジトリ](../Repository/repository.md)の `Model.lean`：`Repository`
