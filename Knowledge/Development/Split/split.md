---
type: concept
title: 割り方
description: Issue の割り方（計画の子の分け方）の費用を、子ごとの、人が確かめる費用と逸脱の費用の和として、割る時点の断面から見込む。割り方のうまさは、同じ親の別の健全な割り方と、この費用で比べる程度である。
tags: [development, split, cost, issue]
sources:
  - resource: ./Model.lean
  - resource: ../Developer/Model.lean
  - resource: ../PullRequest/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-09T00:00:00Z" }
---

# 割り方

[Issue](../Issue/issue.md) の割り方は、子の PR で人が払う認知負荷を決める。スループットを時間ではなく人の認知負荷で測る（処理量 / 人の認知負荷）と、[Requestor](../Requestor/requestor.md) と[プロジェクトマネージャー](../ProjectManager/project-manager.md)が直接回せるつまみは、割り方である。

## Lean で読むもの

`Model.lean` に、次の順で置いている。費用の物差し（人が組み合わせ一つを確かめる費用と、理由一つを書いて読む費用）は、[開発者](../Developer/developer.md)の `Developer` の欄にある。

- 人が確かめる費用：`Evidence.Covers`・`Task.addedBehaviors`・`Task.checkCost`・`Task.checkCost_eq_zero_of_covers`・`Task.addedBehaviors_of_refactoring`・`Task.checkCost_of_refactoring`
- 逸脱の費用：`Task.ForcedOutOfZone`・`Task.not_forcedOutOfZone_of_refactoring`・`Task.Plan.OverrunExpected`・`Task.Plan.not_overrunExpected_of_waits`・`Task.OffForm`・`Task.Plan.overrunCost`・`Task.Plan.deviationCost`・`Task.Plan.justify_le_deviationCost_of_offForm`・`Task.Plan.overrunCost_of_not_waits`・`Task.Plan.overrunCost_of_waits`・`Task.Plan.deviationCost_of_refactoring`
- 割り方の費用：`Task.Plan.refactoringCost`・`Task.Plan.childCost`・`Task.Plan.splitCost`・`Task.Plan.childCost_le_splitCost`・`Task.Plan.childCost_of_refactoring`
- 割り方のうまさ：`Task.Plan.SplitRival`・`Task.Plan.leastSplitCost`・`Task.Plan.splitEntropy`・`Task.Plan.leastSplitCost_le`・`Task.Plan.leastSplitCost_attained`・`Task.Plan.splitRival_self`・`Task.Plan.splitEntropy_eq_zero_iff`・`Task.Plan.splitEntropy_pos_of_cheaper`
- リファクタリングを先に置く費用：`Task.Plan.waitOn`・`Task.Plan.refactorFirst`・`Task.Plan.childCost_waitOn`・`Task.Plan.splitCost_refactorFirst`・`Task.Plan.splitCost_refactorFirst_lt`・`Task.Plan.splitCost_refactorFirst_single`
- 見込みと実績：`PullRequest.undertaken`・`PullRequest.checkedCost`・`PullRequest.checkedCost_of_not_rescoped`・`PullRequest.Unforeseen`・`PullRequest.unforeseen_of_checkedCost_ne`

## 正しさとうまさ

| | 段 | 中身 |
| --- | --- | --- |
| 正しいか | 条件 | 子が親の要件を覆い、進められる（`Task.Plan.HealthyAt`、[Task](../Task/task.md)） |
| うまいか | 程度 | 同じ親の別の健全な割り方より、割り方の費用が小さい（割り方のエントロピーが小さい） |

ソースが設計ルールに適合するか（条件）と、読む費用・エントロピー（程度）の関係と同じ形である。ソースのエントロピー（`Artifact.entropy`、[開発者](../Developer/developer.md)）が、同じ仕様で達成できる最小の読む費用との差であるように、割り方のエントロピーは、同じ親で達成できる最小の割り方の費用との差である。

## 例：レイヤーで割るか、操作の単位で割るか

ログイン画面に「送る」の操作を加える Issue を、二通りに割る。

| 割り方 | 区域の外 | 既定の形 | 人が確かめる |
| --- | --- | --- | --- |
| DB・API・画面の層で三つに割る | 触れにくい（区域が層に沿う） | 前の二つの子は、要件が内部の言葉になり外れる | 「送る」を加える子だけが確かめる |
| 操作「送る」を一つの子にする | 区域が層をまたぐなら触れうる | 外れない | 「送る」を加える子が確かめる |

逸脱のうち区域の外だけを数えると、層で割るほうが良く見える。既定の形と人が確かめる費用まで数えて、はじめて比べられる。

## 見積もりの超過を読む費用で数える

見積もりの超過は、理由を書いて読む費用ではなく、区域のエントロピー分の読む費用で数える。理由で数えると、超過の重さが区域の乱れ方によらず、リファクタリングの子の費用もただになるので、先にリファクタリングを置く効き目を大きく見積もりすぎる。読む費用で数えると、リファクタリングの子も区域を一度読む費用を払う。

そのため、区域 z にエントロピー e がある断面で、z に触れる変更の子 k 個の先頭にリファクタリングを置くと、割り方の費用は (k − 1)·e だけ動く。

| 触れる変更の子 | 先にリファクタリングを置くと |
| --- | --- |
| k ≥ 2 | 費用が真に下がる（`Task.Plan.splitCost_refactorFirst_lt`） |
| k = 1 | 費用は変わらない（`Task.Plan.splitCost_refactorFirst_single`）。その子の PR で整えればよい |

これが、[プロジェクトマネージャー](../ProjectManager/project-manager.md)の見張る、先にリファクタリングを置く決まり（`Issue.RefactoringFirst`）と、置かない理由の、費用の裏づけになる。

## 見込みと実績

割り方の費用は、子の PR が出る前に見込む。比べたい別の割り方には PR がないので、実際の逸脱では比べられないため。見込めない逸脱（写し）は数えない。子の PR の実際の逸脱は、見込みが外れたことを教えるもので、割り直しの合図になる。

子の PR が見込みを外れたか（`PullRequest.Unforeseen`）は、費用の和ではなく、逸脱の種類ごとに比べる。種類ごとに費用の単位が違うためである。人が確かめる費用は、見込みも実績も PR の CI の証拠で測るので、差が出るのは加えた振る舞いが見込みと違うとき、つまり範囲を変えたときに限られる（`PullRequest.checkedCost_of_not_rescoped`）。

## まだ決めていないこと

- 「同じ親」は、計画の根の作業（`task`）が同じことと読む。待つリファクタリングと子の分け方は、割り方の一部なので違ってよい。Issue の文書の違い（題や前提の書き方）は比べない。
- 先にリファクタリングを置く費用は、k 個の子がリファクタリングと同じ区域に触れる場合に限って示した。区域が部分的に重なる場合は扱わない。
