---
type: concept
title: 作業の記録
description: リポジトリの作業を測るための観測の記録。仕事の一片ごとの役割・モデル・時刻・結果と、時刻つきの出来事と、任免を変えた時点を、リポジトリの外に持つ。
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

[リポジトリ](../Repository/repository.md)の出来事は順番だけで並び、時刻を持たない。[開発者](../Developer/developer.md)は読む費用の関数で、どのモデルで動いたかも持たない。作業の記録（`Activity.Log`）は、リポジトリのオーナーがモデル・役割・時間帯ごとに比べられるよう、仕事の一片ごとに、誰がどのモデルでいつやったか、結果どうなったかを持つ。実装を動かして仕様と照らす[観測](../Observation/observation.md)とは別のもので、こちらはリポジトリの作業を観測する。

## リポジトリの外に置く

- 記録は `Repository` のフィールドにしない。リポジトリの決まりも、[PR の承認者](../PullRequestApprover/pull-request-approver.md)と[デプロイの承認者](../DeployApprover/deploy-approver.md)の承認も、記録を読まない。記録があってもなくても、取り返しのつかなさは変わらない。
- リポジトリの記録（Issue・PR・承認・取り込み・デプロイ）とは ID で結ぶ。値の写しを持たないので、リポジトリの記録と食い違わない。
- 結べていること（`Activity.Log.Linked`）は、測るときに突き合わせる前提で、承認の条件ではない。リポジトリの記録が消えずに積まれる限り、一度結べた ID は結べたままである。

## 任免の前後で比べる

役割ごとに、任免を変えた時点を記録する。仕事をしたモデルは、開始の時刻にその役割を任されていたモデルにそろえる。変えた時点より後は後のモデルが任され、前の時刻とほかの役割は変わらないので、任免の前後で記録を分けて比べられる。

## まだ決めていないこと

- 記録から何を測るか（リードタイム、待ち、ボトルネック）は、ここでは定めない。
- 記録をどう集めるかの仕組みは持たない。
- 審査者とリポジトリ報告者は、役割の名前だけを持つ。役割の中身は、それぞれの概念で定める。

## Lean で読むもの

- `Model.lean`：`Activity.Time`・`Activity.Role`・`Activity.Model`・`Activity.Ref`・`Activity.Ids`・`Activity.Ref.Resolves`・`Repository.KeepsRecords`・`Activity.Outcome`・`Activity.Verdict`・`Activity.Event.Kind`・`Activity.Event.Kind.refs`・`Activity.Event`・`Activity.Work`・`Activity.Work.refs`・`Activity.Work.During`・`Activity.Work.Recordable`・`Activity.Appointment`・`Activity.Log`・`Activity.Log.modelAt`・`Activity.Log.appoint`・`Activity.Log.record`・`Activity.Log.Recordable`・`Activity.Log.Linked`
- [リポジトリ](../Repository/repository.md)の `Model.lean`：`Repository`
