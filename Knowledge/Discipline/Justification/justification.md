---
type: concept
title: 理由
description: 規則を満たさないことが、なぜ妥当かの説明。理由の妥当さは人が判定する。Issue では要求の価値を、PR では既定路線との差を述べる。
tags: [discipline, justification]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-23T00:00:00Z" }
---

# 理由

理由（`Justification`）は、何かがなぜ妥当かを述べるもので、中身は定めず、どこで何を述べるかだけを決める。逸脱＋理由の段（`Admits`、[規則の強さ](../discipline.md)）で、満たさない規則に添える。

## Lean で読むもの

- `Model.lean`：`Justification`・`Justification.Sound`

## 理由が置かれる場所

理由は、ほかのトピックのいくつもの場所に置かれる。

| 置かれる場所 | 述べること |
| --- | --- |
| Issue の変更要件（[Issue](../../Development/Issue/issue.md)） | なぜその変更を求めるか（要求の価値）。これが PR の既定路線を定める |
| PR（[PR](../../Development/PullRequest/pull-request.md)） | 既定路線との差がなぜ妥当か（範囲を変えた理由、確かめない部分の理由、見積もりを超えた理由、ブランチの逸脱の理由、写しを入れた時点の理由、作業領域の外に触れた理由） |
| 理由つきの写し（[SSoT](../../Development/SingleSource/single-source.md)） | 写しが、なぜそうあり続けてよいか。写しのそばに置き、PR の理由とは別の事実である |

Issue の理由は、差を正当化するものではない。要求を足せば費用は増えるが、それは価値と引き換えに払うものだからである。差を正当化するのは PR の理由だけで、その差の数だけ承認する人が読む理由が増え、承認の費用が上がる（[PR](../../Development/PullRequest/pull-request.md) の「承認の費用と ROI」）。
