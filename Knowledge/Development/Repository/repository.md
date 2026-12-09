---
type: concept
title: リポジトリ
description: ブランチの集まり。main も幹というブランチで、どのブランチも役割・分かれ元・出来事の履歴を持ち、Issue に依存しない。ブランチへ入れるのも閉じるのも、PR の承認による。今の成果物も、Issue と PR の状態も、履歴と承認から求める。デプロイは、取り込みとは別に幹の断面を外に出す、戻せない出来事で、承認されたものだけが外に出る。外から見える振る舞いの変更は、狭い範囲で出してから広げる。
tags: [development, repository, branch, deploy]
sources:
  - resource: ./Branch.lean
  - resource: ./Model.lean
  - resource: ./Deploy.lean
  - resource: ./DeployApprover.lean
  - resource: ../Deviation/Model.lean
  - resource: ../PullRequest/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-06T00:00:00Z" }
---

# リポジトリ

リポジトリ（`Repository`）は、幹（main）と、幹でないブランチを持つ。作られ閉じられていないすべての Issue、作られたすべての PR、PR の承認の記録、親 Issue と親のブランチの対応、Issue の本文と PR の文書の今の内容、デプロイの記録も持つ。今の成果物も、Issue と PR の状態も、フィールドとしては持たず、main の履歴と承認の記録から求める。状態を別に持つと、履歴と食い違い得るためである。

## Lean で読むもの

- `Branch.lean`（ブランチ）
  - ブランチのモデル：`Branch.Role`・`Branch.Origin`・`Branch.Incoming`・`Branch.Event`・`Branch`・`Branch.artifact`・`Branch.artifactAt`・`Branch.merged`・`Branch.incomings`・`Branch.Closed`・`Branch.Consistent`・`Branch.record` など
  - 衝突の解消：`Branch.resolutions`・`Branch.ResolutionsSound`
  - ブランチの決まり：`Branch.Rooted`・`Branch.ClosedLast`・`Branch.Protected`・`Branch.WellFormed`
- `Model.lean`（リポジトリ）
  - デプロイの記録：`Repository.Deployment`・`Repository.Deployment.Approval`・`Repository.Deployment.Approved`・`Repository.deployed`・`Repository.deployments_modify`・`Repository.deployments_execute`
  - 文書の内容：`Repository.issueContent_modify`・`Repository.pullRequestContent_modify`・`Repository.issueContent_execute`・`Repository.pullRequestContent_execute`
  - 決まり：`Repository.Forked`・`Repository.Based`・`Repository.DeployedFromMain`・`ParentPullRequest.Fits`・`Repository.Sourced`・`Repository.ParentBranch`・`Repository.Paired`・`Repository.WellFormed`
  - ブランチの逸脱：`Repository.Carries`・`Repository.carries_offParent_of_unpaired`・`Repository.not_carries_offParent`・`Repository.not_carries_offParent_of_parentless`・`Repository.Justified`・`Repository.BranchJustified`
  - 承認の実行と PR の一生：`Repository.incoming?`・`Repository.execute`・`Repository.OpenPullRequest`・`Repository.Integrated`・`Repository.Discarded`・`Repository.Merged`
  - main から求めるもの：`Repository.artifact`・`Repository.Consistent`
  - main に届いたブランチと解決：`Repository.Reaches`・`Repository.branch?_main`・`Repository.reaches_main`・`Repository.reaches_of_parent`・`Repository.Resolved`・`Repository.resolved_of_main`・`Repository.resolved_of_reaches`・`Repository.resolved_of_parent`・`Repository.resolved_of_unpaired`・`Repository.reaches_congr`・`Repository.resolved_congr`・`Repository.OpenIssue`
  - Task のマージの記録：`Repository.RefactoringMerged`
  - 費用：`Repository.cost_le_default`
- `Deploy.lean`（デプロイ）
  - デプロイ：`Repository.deployRequest`・`Repository.deploy`・`Repository.deployed_deploy`・`Repository.deployed_execute`・`Repository.approved_of_mem_deployed`
  - 取り込みとの関係：`Repository.main_deploy`・`Repository.branches_deploy`・`Repository.issues_deploy`・`Repository.pullRequests_deploy`・`Repository.approvals_deploy`・`Repository.artifact_deploy`・`Repository.resolved_deploy_iff`・`Repository.deployedFromMain_deploy`
  - 外に出したこと：`Repository.Live`・`Repository.Exposed`・`Repository.Live.exposed`・`Repository.live_deploy_iff`・`Repository.exposed_deploy_of_mem`・`Repository.Exposed.deploy`・`Repository.exposed_execute_iff`・`Repository.exposed_rollback`
  - 外に出す範囲：`Repository.Deployment.LiveAt`・`Repository.Deployment.LiveAt.exists_mem`・`Repository.LiveAt`・`Repository.live_iff_liveAt_zero`・`Repository.ExposedAt`・`Repository.exposed_iff_exposedAt_zero`・`Repository.ExposedAt.mono`・`Repository.LiveAt.exposedAt`・`Repository.ExposedAt.deploy`・`Repository.exposedAt_execute_iff`・`Repository.exposedAt_deploy_iff`・`Repository.liveAt_deploy_of_le`・`Repository.liveAt_deploy_of_lt`・`Repository.scoped_rollback`
  - 範囲を絞って出す決まり：`Repository.Deployment.TriedNarrower`・`Repository.Deployment.Staged`・`Repository.Staged`・`Repository.Deployment.Staged.snoc`・`Repository.staged_execute_iff`・`Repository.Staged.deploy_narrowest`・`Repository.Staged.widen`・`Repository.Staged.first_narrowest`
- `DeployApprover.lean`（デプロイの承認者）
  - 範囲で変わる振る舞い：`Repository.Deployment.liveBehaviors`・`Repository.Deployment.mem_liveBehaviors_iff`・`Repository.Deployment.added`・`Repository.Deployment.removed`・`Repository.Deployment.mem_added_iff`・`Repository.Deployment.mem_removed_iff`・`Repository.Deployment.mem_added_or_removed`
  - 承認者の問いと部分：`Repository.Deployment.Approver.Question.*`・`Repository.Deployment.Approver.Part`・`Repository.Deployment.Approver.Part.topic`・`Repository.Deployment.Approver.parts`
  - 承認者：`Repository.Deployment.Approver.purpose`・`Repository.Deployment.approver`
  - 外に出るものは、承認者が読んでいる：`Repository.Deployment.Approver.reads_added`・`Repository.Deployment.Approver.reads_removed`・`Repository.Deployment.Approver.reads_of_exposedAt_deploy`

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

## 親のブランチに入った子が解決されるまで

| 出来事 | 子の Issue C | 親 Issue P |
| --- | --- | --- |
| C に応える PR を、P の親のブランチへ入れる | 解決されていない。ブランチがまだ main に届いていない | 解決されていない |
| P の親の PR を main へ入れる | 解決された。ブランチが main に届いた（`Repository.Reaches`） | 解決された |

P がさらに親 Q の子なら、P の親の PR は Q の親のブランチへ入る。そのときは、Q の親の PR が main へ入ったときに、C も P も解決される。解決は、main に届いたブランチの履歴から求め、届いたかは親の PR を一段ずつたどって決める。

## 取り込みとデプロイ

| 出来事 | 変えるもの | 戻せるか | 事前に止める人 |
| --- | --- | --- | --- |
| 取り込み（承認の実行） | ブランチと承認の記録。デプロイの記録は変えない | 戻せる。戻す変更を PR で入れる | PR の承認者 |
| デプロイ | デプロイの記録だけ。ブランチ・Issue・PR・承認は変えない | 戻せない。戻した断面を出し直しても、外に出したことは残る | デプロイの承認者 |

例：振る舞い「送る」を足した PR を取り込み、デプロイした。不具合が見つかり、「送る」を消す PR を取り込み、もう一度デプロイした。外に出ているもの（`Repository.Live`）から「送る」は消えるが、外に出したことがあるもの（`Repository.Exposed`）には残る。その間に送られたものは、利用者の側に残っているためである（`Repository.exposed_rollback`）。

## 出す前に止める

取り返しのつかなさは、人が払う費用より優先する。戻せる取り込みに事前に止める人がいるなら、戻せないデプロイにもいる。デプロイの承認は、取り込みの承認と同じく型の段で持ち、承認されたデプロイだけが記録に入る。プロジェクトマネージャーが事後に見張る決まりにしないのは、事後に見つけても外に出たものは戻らないためである。

取り込みの承認とデプロイの承認は別のものである。取り込んでも外には出ないので、PR を承認しても、外に出してよいことにはならない。承認する人は、PR の承認者と同じ人でよい。

| 承認者が読む部分 | 例 |
| --- | --- |
| 出す断面 | 幹の、「送る」を足した PR を取り込んだ時点 |
| 出す範囲 | 輪 0 |
| その範囲で加わる、外から見える振る舞い | 送る |
| その範囲で出なくなる、外から見える振る舞い | なし |

振る舞いを変えると、古い振る舞いが出なくなり、新しい振る舞いが加わる。除くことも、利用者から見えていたものを取り上げるので、加えることと同じく読む。比べる相手は、その範囲に今出ているもので、範囲を絞って出す決まりと同じ読みである。そのため、決まりが問う振る舞いは、どれも承認者が読む部分にある（`Repository.Deployment.mem_added_or_removed`）。

## 範囲を絞って出す

外の巻き込みはなくせないので、量を絞る。デプロイは外に出す範囲を持つ。範囲は入れ子の輪で、広い範囲に出せば、それより狭い輪にも出る。段階的な公開も機能フラグも、狭い輪にだけ出すことと読む。

| 段 | デプロイ | 輪 0 に出ている | 輪 1 に出ている |
| --- | --- | --- | --- |
| 1 | 「送る」を足した断面を、範囲 0 に出す | 送る | （前の断面） |
| 2 | 同じ断面を、範囲 1 に出す | 送る | 送る |

段 1 で不具合が見つかれば、「送る」のない断面を範囲 0 に出し直す。「送る」は輪 1 に出たことがないので、どの輪にも出ていない状態に戻る（`Repository.scoped_rollback`）。それでも、輪 0 に出したことは残る。巻き込んだのは、輪 0 の利用者だけである。

段 2 のように、広い輪で外から見える振る舞いの有無を変えるのは、その輪の最後のデプロイより後に、狭い輪で同じものを出してからにする（`Repository.Staged`）。そうすると、外から見える振る舞いは、初めて外に出すとき、いちばん狭い輪に出る（`Repository.Staged.first_narrowest`）。いちばん狭い輪には、いつでも出せる（`Repository.Staged.deploy_narrowest`）。

決まりが求めるのは、狭い輪で出したことまでである。狭い輪で確かめた結果（問題がなかったか）は持たない。結果を判断するのは人である。

デプロイは、リポジトリが変わる一歩（`Repository.Step`）で、[プロジェクトマネージャー](../ProjectManager/project-manager.md)がこの決まりを見張る。デプロイは取り返しのつかなさが起きる地点そのもので、この決まりはデプロイでだけ破れるためである。

## まだ決めていないこと

- 範囲の最大（すべての利用者）と、環境の種類（ステージングなど）。今は範囲を入れ子の輪として持つだけで、どの輪がすべての利用者かを持たない。
- デプロイする役割をモデルに持つか。今はデプロイする役割がなく、範囲を絞って出す決まりは開発者が受け持つ。
- デプロイの依頼の文書。デプロイの承認者が読む部分と役割は定めたが、PR の文書にあたる、デプロイの依頼の文書とその書き手は、まだ持たない。
- 狭い範囲で出した結果の良し悪しを、承認者がどう判断するか。
- 承認を実行しても、解決されたものが解決されたまま残ること。履歴は積むだけなので成り立つ見込みだが、定理にしていない。
- GitHub との食い違い。親のブランチに入った子の Issue は、親の PR が main に入れば解決されるが、GitHub は既定のブランチ以外へのマージでは Issue を閉じない（[このモデルと GitHub](../GitHub/github.md)）。子の Issue をいつ閉じるかは、まだ決めていない。

## ほかとのつながり

- リポジトリの記録（Issue・PR・承認）は、断面の移り変わりを持つ。断面のドキュメントは今の断面だけを書き、経緯や決定の記録を持たない（`Artifact.DocumentsCurrent`、[成果物](../Artifact/artifact.md)）。今の仕様は、記録をさかのぼらずに、断面のドキュメントで読める（`Artifact.SpecDocumented`）。
- どの Issue のためのブランチかは、ブランチではなく、その Issue に応える PR が持つ（[PR](../PullRequest/pull-request.md)）。ブランチは、develop のように Issue と関係なく生きることもあるためである。
- 決まりと一貫していることは条件の段（`Accepts`）、ブランチの逸脱は逸脱＋理由の段（`Admits`）にある（[規則の強さ](../../Discipline/discipline.md)）。ブランチの逸脱の理由は、それを運ぶ PR の逸脱になる（[PR](../PullRequest/pull-request.md) の「既定路線と逸脱」）。
- 見積もりを超えない PR だけを積み重ねれば、リポジトリの費用は直前の PR の既定路線を超えない（[既定路線と逸脱](../Deviation/deviation.md)）。
- マージの条件に正しさは求めない。逸脱があれば PR が理由を示し、受け入れるかは承認で判断する。
- このモデルのブランチを GitHub でどう実現するかは、[このモデルと GitHub](../GitHub/github.md)で述べる。
- Issue の本文の今の内容は、Issue とは別に持つ。Issue の書き換え（`Repository.rewrite`）と Issue を足すこと（`Repository.addIssue`）は本文を変えず、本文が Issue に合わなければ、Requestor が書き直す（`Repository.describe`、[Requestor](../Requestor/requestor.md)・[プロジェクトマネージャー](../ProjectManager/project-manager.md)）。
