---
type: concept
title: 割り方
description: Issue の割り方（計画の子の分け方）の費用を、子ごとの、人が確かめる費用と逸脱の費用と、区域が重なる並行な子の衝突の費用の和として、割る時点の断面から見込む。割り方のうまさは、同じ親の別の健全な割り方と、この費用で比べる程度である。割り直しは、親の要件を保ったまま、この費用を大きくしない書き換えである。
tags: [development, split, cost, issue]
sources:
  - resource: ./Model.lean
  - resource: ../Developer/Model.lean
  - resource: ../PullRequest/Model.lean
  - resource: ../../InformationArchitecture/Map/Zone.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-10T00:00:00Z" }
---

# 割り方

[Issue](../Issue/issue.md) の割り方は、子の PR で人が払う認知負荷を決める。スループットを時間ではなく人の認知負荷で測る（処理量 / 人の認知負荷）と、[Requestor](../Requestor/requestor.md) と[プロジェクトマネージャー](../ProjectManager/project-manager.md)が直接回せるつまみは、割り方である。

## Lean で読むもの

`Model.lean` に、次の順で置いている。費用の物差し（人が組み合わせ一つを確かめる費用と、理由一つを書いて読む費用）は、[開発者](../Developer/developer.md)の `Developer` の欄にある。

- 人が確かめる費用：`Evidence.Covers`・`Task.addedBehaviors`・`Task.checkCost`・`Task.checkCost_eq_zero_of_covers`・`Task.addedBehaviors_of_refactoring`・`Task.checkCost_of_refactoring`
- 逸脱の費用：`Task.ForcedOutOfZone`・`Task.not_forcedOutOfZone_of_refactoring`・`Task.Plan.OverrunExpected`・`Task.Plan.not_overrunExpected_of_waits`・`Task.OffForm`・`Task.Plan.overrunCost`・`Task.Plan.deviationCost`・`Task.Plan.justify_le_deviationCost_of_offForm`・`Task.Plan.overrunCost_of_not_waits`・`Task.Plan.overrunCost_of_waits`・`Task.Plan.deviationCost_of_refactoring`
- 衝突の費用：`Task.Plan.Ordered`・`Task.Plan.Parallel`・`Task.Plan.Conflicts`・`Task.Plan.Conflicts.symm`・`Task.Plan.conflictCount`・`Task.Plan.conflictCost`・`Task.Plan.Ordered.map`
- 割り方の費用：`Task.Plan.refactoringCost`・`Task.Plan.childCost`・`Task.Plan.splitCost`・`Task.Plan.childCost_le_splitCost`・`Task.Plan.childCost_of_refactoring`
- 割り方のうまさ：`Task.Plan.SplitRival`・`Task.Plan.leastSplitCost`・`Task.Plan.splitEntropy`・`Task.Plan.leastSplitCost_le`・`Task.Plan.leastSplitCost_attained`・`Task.Plan.splitRival_self`・`Task.Plan.splitEntropy_eq_zero_iff`・`Task.Plan.splitEntropy_pos_of_cheaper`
- リファクタリングを先に置く費用：`Task.Plan.waitOn`・`Task.Plan.refactorFirst`・`Task.Plan.childCost_waitOn`・`Task.Plan.conflictCount_refactorFirst`・`Task.Plan.splitCost_refactorFirst`・`Task.Plan.splitCost_refactorFirst_lt`・`Task.Plan.splitCost_refactorFirst_single`
- 割り直し：`Task.Plan.Resplit`・`Task.Plan.Resplit.healthyAt`・`Task.Plan.Resplit.done_mem`・`Task.Plan.Resplit.requirements_eq`・`Task.Plan.leastSplitCost_eq_of_rival`・`Task.Plan.Resplit.splitEntropy_le`・`Task.Plan.refactorFirst_healthyAt`・`Task.Plan.resplit_refactorFirst`・`Task.Plan.Resplit.trans`・`Task.Plan.exists_resplit_least`
- 区域が重なる子を待たせる：`Task.Plan.splitCost_lt_of_ordered`・`Task.Plan.after`・`Task.Plan.childCost_after`・`Task.Plan.childCost_waitOn_le`・`Task.Plan.replace`・`Task.Plan.resplit_replace`・`Task.Plan.splitCost_replace_after_lt`・`Task.Plan.splitCost_replace_waitOn_lt`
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

## 区域が重なる並行な子の衝突

並行して進めた子の区域が重なると、あとから入る子の PR で衝突を解く。子ごとの費用だけを数えると、区域の重なる子を並行させても、順番に並べても、同じ費用に見える。そこで、子の組ごとに衝突を数える。

| 子の組 | 衝突の費用 |
| --- | --- |
| 区域が重なり（`Map.Zone.Overlaps`、[地図](../../InformationArchitecture/Map/map.md)）、どちらももう一方の後に来ない | あり |
| 区域が重ならない | なし |
| 一方がもう一方の後に来る（`Task.Plan.Precedes` をたどって） | なし |

区域が重なる並行な二つの子の一方を、もう一方の後に来るように割り直すと、その組の衝突が消え、ほかの組の衝突は増えないので、割り方の費用は真に下がる。待たせ方は、先の子が変更なら、待たせる子の前提にその要件を足し（`Task.Plan.splitCost_replace_after_lt`）、先の子がリファクタリングなら、待つリファクタリングに足す（`Task.Plan.splitCost_replace_waitOn_lt`）。これが、[プロジェクトマネージャー](../ProjectManager/project-manager.md)の見張る、区域が重なる開いた Issue を待たせる決まりの、費用の裏づけになる。

## 見積もりの超過を読む費用で数える

見積もりの超過は、理由を書いて読む費用ではなく、区域のエントロピー分の読む費用で数える。理由で数えると、超過の重さが区域の乱れ方によらず、リファクタリングの子の費用もただになるので、先にリファクタリングを置く効き目を大きく見積もりすぎる。読む費用で数えると、リファクタリングの子も区域を一度読む費用を払う。

そのため、区域 z にエントロピー e がある断面で、z に触れる変更の子 k 個の先頭にリファクタリングを置くと、割り方の費用は (k − 1)·e だけ動く。

| 触れる変更の子 | 先にリファクタリングを置くと |
| --- | --- |
| k ≥ 2 | 費用が真に下がる（`Task.Plan.splitCost_refactorFirst_lt`） |
| k = 1 | 費用は変わらない（`Task.Plan.splitCost_refactorFirst_single`）。その子の PR で整えればよい |

これが、[プロジェクトマネージャー](../ProjectManager/project-manager.md)の見張る、先にリファクタリングを置く決まり（`Issue.RefactoringFirst`）と、置かない理由の、費用の裏づけになる。

先頭に足すリファクタリングは、衝突の費用を変えない場合に限って比べる（`Task.Plan.conflictCount_refactorFirst`）。区域 z に触れる子は k 個の子のすべてで、ほかの子の区域は z と重ならず、足すリファクタリングは今の子でなく、どの子もそれより先に来ない。ほかの子が z と重なれば、先頭のリファクタリングとその子が並行に重なり、衝突が本当に増える。

## 割り直し

リファクタリングは、振る舞いを変えずに、読む費用を下げる。割り直し（`Task.Plan.Resplit`）は、その Issue の木の版である。済んでいない親 Issue の子を書き換え、次の三つを保つ。

| 保つもの | 中身 |
| --- | --- |
| 親の要件 | 根の作業（`task`）を変えない。書き換えるのは、子の分け方と、子が待つリファクタリングだけ（`Task.Plan.Resplit.requirements_eq`） |
| 健全さ | 割り直したあとも健全である（`Task.Plan.Resplit.healthyAt`） |
| 済んだ子 | すでに取り込まれた子は取り消せないので、新しい子に残る（`Task.Plan.Resplit.done_mem`） |

そのうえで、割り方の費用を大きくしない。比べる相手（同じ親の健全な割り方）は親の作業だけで決まるので、最小の割り方の費用は割り直しで変わらず、割り方のエントロピーは増えない（`Task.Plan.Resplit.splitEntropy_le`）。リポジトリでは、[Requestor](../Requestor/requestor.md) が分解の手当てを済んでいない親に当てて割り直す。新しい子に残らなかった元の子とその子孫は、ほかの開いた親の子でなければ、その手当ての中で閉じる。

先頭にリファクタリングを足すこと（`Task.Plan.refactorFirst`）は、割り直しの代表例である（`Task.Plan.resplit_refactorFirst`）。足すリファクタリングが今は Blocked でないこと、つまり先頭のリファクタリングの前提が閉じていることを前提に置く。先頭のリファクタリングが進められなければ、それを待つ子も進められず、割り直した計画が止まるため。待たせる子は、済んでいない変更の子に限る。済んだ子を待たせると、済んだ子を書き換えることになるため。

## 見込みと実績

割り方の費用は、子の PR が出る前に見込む。比べたい別の割り方には PR がないので、実際の逸脱では比べられないため。見込めない逸脱（写し）は数えない。子の PR の実際の逸脱は、見込みが外れたことを教えるもので、割り直しの合図になる。

子の PR が見込みを外れたか（`PullRequest.Unforeseen`）は、費用の和ではなく、逸脱の種類ごとに比べる。種類ごとに費用の単位が違うためである。人が確かめる費用は、見込みも実績も PR の CI の証拠で測るので、差が出るのは加えた振る舞いが見込みと違うとき、つまり範囲を変えたときに限られる（`PullRequest.checkedCost_of_not_rescoped`）。見込みが外れたら、[プロジェクトマネージャー](../ProjectManager/project-manager.md)が、その親 Issue の割り直しを Requestor に求める（`ProjectManager.Norm.reconsidered`）。

## まだ決めていないこと

- 「同じ親」は、計画の根の作業（`task`）が同じことと読む。待つリファクタリングと子の分け方は、割り方の一部なので違ってよい。Issue の文書の違い（題や前提の書き方）は比べない。
- 先にリファクタリングを置く費用は、k 個の子がリファクタリングと同じ区域に触れる場合に限って示した。区域が部分的に重なる場合は扱わない。
- 衝突を解く費用を、理由を書いて読む費用（`Developer.justify`）と分けるか。今は、衝突をどう解いたかを書いて読むことを、理由一つを書いて読むことと同じ形と見て、同じ単位で数える。
- 前提に要件を足して待たせる形（`Task.Plan.splitCost_replace_after_lt`）は、待たせる子がリファクタリングでない場合に限って示した。リファクタリングは、ほかの子の待つリファクタリングとして指されうるので、置き換えるとその順番が切れる。
- 割り直しで閉じた Issue に応える PR も、解決済みのままリポジトリに残る親 Issue の子なら、その親について、親のブランチへ入れない逸脱を運ぶ。解決済みの親は開いた Issue ではないので、閉じるかを決めるときには数えない。閉じた Issue の PR とブランチの片づけと合わせて扱う。
