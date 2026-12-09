---
type: concept
title: リポジトリ
description: ブランチの集まり。main も幹というブランチで、どのブランチも役割・分かれ元・出来事の履歴を持ち、Issue に依存しない。ブランチへ入れるのも閉じるのも、PR の承認による。今の成果物も、Issue と PR の状態も、履歴と承認から求める。
tags: [development, repository, branch]
sources:
  - resource: ./Branch.lean
  - resource: ./Model.lean
  - resource: ../Deviation/Model.lean
  - resource: ../PullRequest/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-06T00:00:00Z" }
---

# リポジトリ

リポジトリ（`Repository`）は、幹（main）と、幹でないブランチを持つ。作られ閉じられていないすべての Issue、作られたすべての PR、PR の承認の記録、親 Issue と親のブランチの対応、Issue の本文と PR の文書の今の内容も持つ。今の成果物も、Issue と PR の状態も、フィールドとしては持たず、main の履歴と承認の記録から求める。状態を別に持つと、履歴と食い違い得るためである。

## Lean で読むもの

- `Branch.lean`（ブランチ）
  - ブランチのモデル：`Branch.Role`・`Branch.Origin`・`Branch.Incoming`・`Branch.Event`・`Branch`・`Branch.artifact`・`Branch.artifactAt`・`Branch.merged`・`Branch.incomings`・`Branch.Closed`・`Branch.Consistent`・`Branch.record` など
  - 衝突の解消：`Branch.resolutions`・`Branch.ResolutionsSound`
  - ブランチの決まり：`Branch.Rooted`・`Branch.ClosedLast`・`Branch.Protected`・`Branch.WellFormed`
- `Model.lean`（リポジトリ）
  - 文書の内容：`Repository.issueContent_modify`・`Repository.pullRequestContent_modify`・`Repository.issueContent_execute`・`Repository.pullRequestContent_execute`
  - 決まり：`Repository.Forked`・`Repository.Based`・`ParentPullRequest.Fits`・`Repository.Sourced`・`Repository.ParentBranch`・`Repository.Paired`・`Repository.WellFormed`
  - ブランチの逸脱：`Repository.Carries`・`Repository.carries_offParent_of_unpaired`・`Repository.not_carries_offParent`・`Repository.not_carries_offParent_of_parentless`・`Repository.Justified`・`Repository.BranchJustified`
  - 承認の実行と PR の一生：`Repository.incoming?`・`Repository.execute`・`Repository.OpenPullRequest`・`Repository.Integrated`・`Repository.Discarded`・`Repository.Merged`
  - main から求めるもの：`Repository.artifact`・`Repository.Consistent`・`Repository.Resolved`・`Repository.OpenIssue`
  - Task のマージの記録：`Repository.RefactoringMerged`
  - 費用：`Repository.cost_le_default`

## ブランチの役割の使い分け

| 役割（`Branch.Role`） | 例 |
| --- | --- |
| 幹（`trunk`） | main |
| 長命の統合（`longIntegration`） | develop。子の PR を受け続け、閉じなくてよい |
| 短命の統合（`shortIntegration`） | 親 Issue の親のブランチ。子の PR を集め、上へ取り込んで閉じる |
| 作業（`work`） | Issue 一つ分の変更を積むブランチ |

- 短命の統合ブランチは、長く生きるほど、分かれ元との差を取り込み直す（アップデートする）手間がかかる。
- 短命の統合ブランチを持つと、上へ取り込む PR の承認で必ず振り返ることになる。子をすべて直接 main に入れると、振り返りは、誰かが思い出さないと起きない。

## ブランチの逸脱の例

| 逸脱（`PullRequest.BranchDeviation`） | 例 |
| --- | --- |
| 分かれ元以外へ入れる（`offOrigin`） | develop から切った release を main へ入れる。main から切った hotfix を develop へも入れる |
| 分かれ元以外から取り込む（`foreignUpdate`） | 兄弟のブランチの変更を、アップデートで取り込む |
| 閉じない役割のブランチを閉じる（`closesLongLived`） | 使わなくなった develop を閉じる |
| 作業ブランチが子の PR を受ける（`intoWork`） | 作業ブランチに、さらに子の PR を入れる |
| 親のブランチへ入れない（`offParent`） | 親のブランチを持たず、子の PR を main へ直接入れる |

親のブランチへ入れない逸脱は、いまリポジトリにある親 Issue の子に応える PR だけが運ぶ。割り直しで外れた子に応える PR も、閉じた親 Issue の子に応える PR も、同じ読みで運ばない（`Repository.not_carries_offParent_of_parentless`）。外れた子は書き換えた親の子でなくなり、閉じた親はリポジトリから外れるためである。外れた子が別の開いた親の子として残れば、その親について数え続ける。

閉じる前の親子の対応で数え続ける読みは取らない。リポジトリは今の Issue だけを持ち、書き換えや閉じた履歴を持たないので、その読みには、状態を履歴とは別に持たせることになる。閉じた Issue に応える PR は、逸脱として理由を求めるのではなく、片づけの対象になる。

## 承認したときに起きること

| 提案 | 入れ先 | 出し元 |
| --- | --- | --- |
| 取り込み | 中身をマージする | 上への取り込みを積む。短命のブランチなら閉じる |
| 破棄 | 変わらない | 閉じる |

## ほかとのつながり

- リポジトリの記録（Issue・PR・承認）は、断面の移り変わりを持つ。断面のドキュメントは今の断面だけを書き、経緯や決定の記録を持たない（`Artifact.DocumentsCurrent`、[成果物](../Artifact/artifact.md)）。今の仕様は、記録をさかのぼらずに、断面のドキュメントで読める（`Artifact.SpecDocumented`）。
- どの Issue のためのブランチかは、ブランチではなく、その Issue に応える PR が持つ（[PR](../PullRequest/pull-request.md)）。ブランチは、develop のように Issue と関係なく生きることもあるためである。
- 決まりと一貫していることは条件の段（`Accepts`）、ブランチの逸脱は逸脱＋理由の段（`Admits`）にある（[規則の強さ](../../Discipline/discipline.md)）。ブランチの逸脱の理由は、それを運ぶ PR の逸脱になる（[PR](../PullRequest/pull-request.md) の「既定路線と逸脱」）。
- 見積もりを超えない PR だけを積み重ねれば、リポジトリの費用は直前の PR の既定路線を超えない（[既定路線と逸脱](../Deviation/deviation.md)）。
- マージの条件に正しさは求めない。逸脱があれば PR が理由を示し、受け入れるかは承認で判断する。
- このモデルのブランチを GitHub でどう実現するかは、[このモデルと GitHub](../GitHub/github.md)で述べる。
- Issue の本文の今の内容は、Issue とは別に持つ。Issue の書き換え（`Repository.rewrite`）と Issue を足すこと（`Repository.addIssue`）は本文を変えず、本文が Issue に合わなければ、Requestor が書き直す（`Repository.describe`、[Requestor](../Requestor/requestor.md)・[プロジェクトマネージャー](../ProjectManager/project-manager.md)）。
