---
type: concept
title: 割り方
description: Issue の割り方（計画の子の分け方）の費用を、子ごとの、人が確かめる費用と逸脱の費用の和として、割る時点の断面から見込む。割り方が正しいか（健全）とは別に、うまいかを比べる程度の材料になる。
tags: [development, split, cost, issue]
sources:
  - resource: ./Model.lean
  - resource: ../Developer/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-09T00:00:00Z" }
---

# 割り方

[Issue](../Issue/issue.md) の割り方は、子の PR で人が払う認知負荷を決める。スループットを時間ではなく人の認知負荷で測る（処理量 / 人の認知負荷）と、[Requestor](../Requestor/requestor.md) と[プロジェクトマネージャー](../ProjectManager/project-manager.md)が直接回せるつまみは、割り方である。

## Lean で読むもの

`Model.lean` に、次の順で置いている。費用の物差し（人が組み合わせ一つを確かめる費用と、理由一つを書いて読む費用）は、[開発者](../Developer/developer.md)の `Developer` の欄にある。

- 人が確かめる費用：`Evidence.Covers`・`Task.addedBehaviors`・`Task.checkCost`・`Task.checkCost_eq_zero_of_covers`・`Task.addedBehaviors_of_refactoring`・`Task.checkCost_of_refactoring`
- 逸脱の費用：`Task.ForcedOutOfZone`・`Task.not_forcedOutOfZone_of_refactoring`・`Task.Plan.OverrunExpected`・`Task.Plan.not_overrunExpected_of_waits`・`Task.OffForm`・`Task.Plan.deviationCost`・`Task.Plan.justify_le_deviationCost_of_offForm`・`Task.Plan.deviationCost_of_refactoring`
- 割り方の費用：`Task.Plan.childCost`・`Task.Plan.splitCost`・`Task.Plan.childCost_le_splitCost`・`Task.Plan.childCost_of_refactoring`

## 正しさとうまさ

| | 段 | 中身 |
| --- | --- | --- |
| 正しいか | 条件 | 子が親の要件を覆い、進められる（`Task.Plan.HealthyAt`、[Task](../Task/task.md)） |
| うまいか | 程度 | 割り方の費用が小さい |

ソースが設計ルールに適合するか（条件）と、読む費用・エントロピー（程度）の関係と同じ形である。

## 例：レイヤーで割るか、操作の単位で割るか

ログイン画面に「送る」の操作を加える Issue を、二通りに割る。

| 割り方 | 区域の外 | 既定の形 | 人が確かめる |
| --- | --- | --- | --- |
| DB・API・画面の層で三つに割る | 触れにくい（区域が層に沿う） | 前の二つの子は、要件が内部の言葉になり外れる | 「送る」を加える子だけが確かめる |
| 操作「送る」を一つの子にする | 区域が層をまたぐなら触れうる | 外れない | 「送る」を加える子が確かめる |

逸脱のうち区域の外だけを数えると、層で割るほうが良く見える。既定の形と人が確かめる費用まで数えて、はじめて比べられる。

## 見込みと実績

割り方の費用は、子の PR が出る前に見込む。比べたい別の割り方には PR がないので、実際の逸脱では比べられないため。見込めない逸脱（写し）は数えない。子の PR の実際の逸脱は、見込みが外れたことを教えるもので、割り直しの合図になる。

## まだ決めていないこと

- 見積もりの超過を、理由を書いて読む費用で数えるか、区域のエントロピー分の読む費用で数えるか。今は前者で数えている。
- 割り方どうしを比べる程度（うまさ）と、リファクタリングを先に置くと費用が下がること。どちらも、ここに置いた費用を使う。
