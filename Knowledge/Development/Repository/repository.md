---
type: concept
title: リポジトリ
description: ブランチの集まり。main も幹というブランチで、どのブランチも役割・分かれ元・出来事の履歴を持ち、Issue に依存しない。ブランチへ入れるのも閉じるのも、PR の承認による。今の成果物も、Issue と PR の状態も、履歴と承認から求める。デプロイは、取り込みとは別に幹の断面を外に出す、戻せない出来事で、承認されたものだけが外に出る。外から見える振る舞いの変更は、狭い範囲で出してから広げる。リポジトリの性能は、作業の記録から、リードタイムと七つの待ちで測る。
tags:
  - development
  - repository
  - branch
  - deploy
  - performance
sources:
  - resource: ./Branch.lean
  - resource: ./Model.lean
  - resource: ./Deploy.lean
  - resource: ../DeployApprover/Model.lean
  - resource: ../Deviation/Model.lean
  - resource: ../PullRequest/Model.lean
  - resource: ./Performance.lean
  - resource: ../Activity/Model.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-21T00:00:00Z"
---

# リポジトリ

今の[成果物](../Artifact/artifact.md)を知るには幹（main）の履歴を、子の [PR](../PullRequest/pull-request.md) がどこまで取り込まれたかを知るには親のブランチと承認の記録をたどる。取り込んだ変更が利用者に届いた時点を調べるときは、デプロイの記録を見る。

## ブランチの役割の使い分け

| 役割（`Branch.Role`）            | 例                                                            |
| -------------------------------- | ------------------------------------------------------------- |
| 幹（`trunk`）                    | main                                                          |
| 長命の統合（`longIntegration`）  | develop。子の PR を受け続け、閉じなくてよい                   |
| 短命の統合（`shortIntegration`） | 親 Issue の親のブランチ。子の PR を集め、上へ取り込んで閉じる |
| 作業（`work`）                   | Issue 一つ分の変更を積むブランチ                              |

- 短命の統合ブランチは、長く生きるほど、分かれ元との差を取り込み直す（アップデートする）手間がかかる。
- 短命の統合ブランチを持つと、上へ取り込む PR の承認で必ず振り返ることになる。子をすべて直接 main に入れると、振り返りは、誰かが思い出さないと起きない。

## ブランチの逸脱の例

| 逸脱（`PullRequest.BranchDeviation`）               | 例                                                                                        |
| --------------------------------------------------- | ----------------------------------------------------------------------------------------- |
| 分かれ元以外へ入れる（`offOrigin`）                 | develop から切った release を main へ入れる。main から切った hotfix を develop へも入れる |
| 分かれ元以外から取り込む（`foreignUpdate`）         | 兄弟のブランチの変更を、アップデートで取り込む                                            |
| 閉じない役割のブランチを閉じる（`closesLongLived`） | 使わなくなった develop を閉じる                                                           |
| 作業ブランチが子の PR を受ける（`intoWork`）        | 作業ブランチに、さらに子の PR を入れる                                                    |
| 親のブランチへ入れない（`offParent`）               | 親のブランチを持たず、子の PR を main へ直接入れる                                        |

親のブランチへ入れない逸脱は、いまリポジトリにある親 Issue の子に応える PR だけが運ぶ。割り直しで外れた子に応える PR も、閉じた親 Issue の子に応える PR も、同じ読みで運ばない（`Repository.not_carries_offParent_of_parentless`）。外れた子は書き換えた親の子でなくなり、閉じた親はリポジトリから外れるためである。外れた子が別の開いた親の子として残れば、その親について数え続ける。ここでの閉じるは、Issue をリポジトリから外すこと（`Repository.close`）で、GitHub で Issue を閉じることとは別である（「親のブランチに入った子が閉じ、解決されるまで」）。

閉じる前の親子の対応で数え続ける読みは取らない。リポジトリは今の Issue だけを持ち、書き換えや閉じた履歴を持たないので、その読みには、状態を履歴とは別に持たせることになる。閉じた Issue に応える PR は、逸脱として理由を求めるのではなく、片づけの対象になる。

## 承認したときに起きること

| 提案     | 入れ先           | 出し元                                         |
| -------- | ---------------- | ---------------------------------------------- |
| 取り込み | 中身をマージする | 上への取り込みを積む。短命のブランチなら閉じる |
| 破棄     | 変わらない       | 閉じる                                         |

## 実施と修正を別々にたどる

[品質保証](../QualityAssurance/quality-assurance.md)のあとで修正が main に届いたら、修正前の版を調べた事実は残る。修正後の版を出すときに読むのは、その版を調べた記録である。修正の PR から分かるのは、どの変更が届いたかまでである。

## 親のブランチに入った子が閉じ、解決されるまで

| 出来事                                     | 子の Issue C                                                                                         | 親 Issue P                   |
| ------------------------------------------ | ---------------------------------------------------------------------------------------------------- | ---------------------------- |
| C に応える PR を、P の親のブランチへ入れる | 閉じる。親のブランチで済んだ（`Issue.DoneAt`）。解決されていない。ブランチがまだ main に届いていない | 開いている。解決されていない |
| P の親の PR を main へ入れる               | 閉じたまま、解決された。ブランチが main に届いた（`Repository.Reaches`）                             | `Closes` で閉じ、解決された  |

子の Issue は、子の PR が親のブランチに取り込まれた時点で閉じ、main への到達は待たない。閉じるのは作業が済んだからで、解決されるのは変更が main に届いたからである。子を main に届くまで開いておくと、子が閉じるのを待って親の PR を出し、親の PR が main に入るのを待って子を閉じることになり、待ち合いが輪になる。

このモデルは、閉じたことを定義として持たない。閉じることは、子が済んだこと（`Issue.DoneAt`）を GitHub で実現したものである（[このモデルと GitHub](../GitHub/github.md)）。このモデルの開いている Issue（`Repository.OpenIssue`）は解決されていない Issue なので、閉じた子も、親の PR が main に入るまでは開いている Issue に数える。Requestor が割り直しで閉じる（`Repository.close`）のは、もう誰も求めない Issue をリポジトリから外すことで、子が済んで閉じることとは別である。閉じた子は、リポジトリから外さずに残す。

親を割り直しても、閉じた子は済んだ子として残し、開き直さない。取り込んだ変更は取り消せないためである。その変更は親のブランチに入っており、子の並びを書き換えても、親の PR が main に入れば解決される。解決は Issue の並びによらないためである（`Repository.resolved_congr`）。

閉じた子をリポジトリに残すことも、割り直しで済んだ子として残すことも、決まりであって、Lean は保証していない。子が済んだか（`Issue.DoneAt`）は、どの成果物で見るかによる。親のブランチの成果物では済んでいても、割り直し（`Task.Plan.Resplit`）を当てる Requestor とプロジェクトマネージャーは、子が済んだかを main の成果物（`Repository.artifact`）で決める。そのため、親のブランチにだけ入った閉じた子は、割り直しで済んだ子に数えられるとは限らない（子の要件がすでに main にあれば数えられる）。割り直しが残すのは、main の成果物で済んだ子だけである。

P がさらに親 Q の子なら、P の親の PR は Q の親のブランチへ入り、P もそのとき閉じる。Q の親の PR が main へ入ったときに、C も P も解決される。解決は、main に届いたブランチの履歴から求め、届いたかは親の PR を一段ずつたどって決める。

## 取り込みとデプロイ

| 出来事                 | 変えるもの                                              | 戻せるか                                                 | 事前に止める人                                                 |
| ---------------------- | ------------------------------------------------------- | -------------------------------------------------------- | -------------------------------------------------------------- |
| 取り込み（承認の実行） | ブランチと承認の記録。デプロイの記録は変えない          | 戻せる。戻す変更を PR で入れる                           | [PR の承認者](../PullRequestApprover/pull-request-approver.md) |
| デプロイ               | デプロイの記録だけ。ブランチ・Issue・PR・承認は変えない | 戻せない。戻した断面を出し直しても、外に出したことは残る | [デプロイの承認者](../DeployApprover/deploy-approver.md)       |

例：振る舞い「送る」を足した PR を取り込み、デプロイした。不具合が見つかり、「送る」を消す PR を取り込み、もう一度デプロイした。外に出ているもの（`Repository.Live`）から「送る」は消えるが、外に出したことがあるもの（`Repository.Exposed`）には残る。その間に送られたものは、利用者の側に残っているためである（`Repository.exposed_rollback`）。

## 出す前に止める

取り返しのつかなさは、人が払う費用より優先する。戻せる取り込みに事前に止める人がいるなら、戻せないデプロイにもいる。デプロイの承認は、取り込みの承認と同じく型の段で持ち、承認されたデプロイだけが記録に入る。プロジェクトマネージャーが事後に見張る決まりにしないのは、事後に見つけても外に出たものは戻らないためである。

取り込みの承認とデプロイの承認は別のものである。取り込んでも外には出ないので、PR を承認しても、外に出してよいことにはならない。承認する人は、[PR の承認者](../PullRequestApprover/pull-request-approver.md)と同じ人でよい。

| 承認者が読む部分                                                                   | 例                                                                   |
| ---------------------------------------------------------------------------------- | -------------------------------------------------------------------- |
| 出す断面                                                                           | 幹の、「送る」を足した PR を取り込んだ時点                           |
| 出す範囲                                                                           | 輪 0                                                                 |
| その範囲で加わる、外から見える振る舞い                                             | 送る                                                                 |
| その範囲で出なくなる、外から見える振る舞い                                         | なし                                                                 |
| 品質保証を実施した断面が出す断面と同じか                                           | 同じ                                                                 |
| 前の断面の結果を使った項目とその理由                                               | 「送る」の目視確認（直前の断面の結果を使用。修正が触れていないため） |
| 前の断面の結果を使った項目が覆う、その範囲で加わる・出なくなる外から見える振る舞い | 送る                                                                 |
| 観測できない要件とその理由                                                         | 送信内容を診断に書き出さない（診断に送信内容を渡す経路がないため）   |

振る舞いを変えると、古い振る舞いが出なくなり、新しい振る舞いが加わる。除くことも、利用者から見えていたものを取り上げるので、加えることと同じく読む。比べる相手は、その範囲に今出ているもので、範囲を絞って出す決まりと同じ読みである。そのため、決まりが問う振る舞いは、どれも承認者が読む部分にある（`Repository.Deployment.mem_added_or_removed`）。

[品質保証](../QualityAssurance/quality-assurance.md)のあとに修正が幹に届いたまま修正後の断面を出そうとすると、実施した断面が出す断面と同じでないことが表に出る。このとき、出す断面の実施がないため、前の断面の結果を使った項目も、その項目が覆う加わる・出なくなる外から見える振る舞いも「なし」と読まれる。出す断面で実施した記録に前の断面の結果を使った項目があり、その項目がデプロイで加わる・出なくなる外から見える振る舞いを覆うなら、その振る舞いが表に出る。たとえば振る舞いを変えたとき、手順にその名前を持つ[ユースケース](../UseCase/use-case.md)の項目で前の断面の結果を使っていれば、古い振る舞いと新しい振る舞いの両方がここに入る。前の断面の結果を使ってよいかは、狭い輪に出すか広い輪に出すかも含め、取り返しのつかなさで承認者が判断する。同じ項目でも、輪 0 なら認め、輪 1 に広げるときは確かめ直す判断があり得る。

## 範囲を絞って出す

外の巻き込みはなくせないので、量を絞る。デプロイは外に出す範囲を持つ。範囲は入れ子の輪で、広い範囲に出せば、それより狭い輪にも出る。段階的な公開も機能フラグも、狭い輪にだけ出すことと読む。

| 段  | デプロイ                              | 輪 0 に出ている | 輪 1 に出ている |
| --- | ------------------------------------- | --------------- | --------------- |
| 1   | 「送る」を足した断面を、範囲 0 に出す | 送る            | （前の断面）    |
| 2   | 同じ断面を、範囲 1 に出す             | 送る            | 送る            |

段 1 で不具合が見つかれば、「送る」のない断面を範囲 0 に出し直す。「送る」は輪 1 に出たことがないので、どの輪にも出ていない状態に戻る（`Repository.scoped_rollback`）。それでも、輪 0 に出したことは残る。巻き込んだのは、輪 0 の利用者だけである。

段 2 のように、広い輪で外から見える振る舞いの有無を変えるのは、その輪の最後のデプロイより後に、狭い輪で同じものを出してからにする（`Repository.Staged`）。そうすると、外から見える振る舞いは、初めて外に出すとき、いちばん狭い輪に出る（`Repository.Staged.first_narrowest`）。いちばん狭い輪には、いつでも出せる（`Repository.Staged.deploy_narrowest`）。

決まりが求めるのは、狭い輪で出したことまでである。狭い輪で確かめた結果（問題がなかったか）は持たない。結果を判断するのは人である。

デプロイは、リポジトリが変わる一歩（`Repository.Step`）で、[プロジェクトマネージャー](../ProjectManager/project-manager.md)がこの決まりを見張る。デプロイは取り返しのつかなさが起きる地点そのもので、この決まりはデプロイでだけ破れるためである。

## リポジトリの性能を測る

測るものは、[作業の記録](../Activity/activity.md)から読む。リポジトリの決まりも承認も、測ったものを読まない。速さを理由に、取り返しのつかなさの確かめを削らないためである。

二つのリードタイムの終わりは、「親のブランチに入った子が閉じ、解決されるまで」の表の二つの行に当たる。作業のリードタイムは子が閉じる行で、解決のリードタイムは子が解決される行で終わる。二つの差の w5 と w6 は、親の PR を待つ時間で、子をいくつ束ねるかで変わる。二つの終わりの時刻は、子が済んだこと（`Issue.DoneAt`）と、済んだブランチが main に届いたこと（`Repository.Reaches`）に結ぶ（`Performance.Flow.Ends`）。リポジトリが時刻を持たないので、この結びは測るときの前提である。

| 時刻 | 出来事                       | 始まる待ち |
| ---- | ---------------------------- | ---------- |
| 0    | Issue が開く                 | w1         |
| 2    | 着手                         | w2         |
| 10   | PR を出す                    | w3         |
| 15   | 差し戻される                 | w2         |
| 20   | 出し直す                     | w3         |
| 25   | 承認される                   | w4         |
| 30   | 親のブランチに入る（閉じる） | w5         |
| 40   | 親 PR が出る                 | w6         |
| 50   | main に届く（解決される）    | なし       |

この例では、作業のリードタイムが 30、解決のリードタイムが 50 で、差の 20 が w5 と w6 である。12 に本人へ問い、14 に返事が来たなら、その 2 は w7 で、w2 の途中に重なる。

- ボトルネックは w7 も含めて比べる。w7 は本人の判断待ちで、ほかの待ちと重なるが、本人に何を問うかで減らせる待ちだからである。
- Little の法則は、開いていた期間の並びについて示した。開いている Issue（`Repository.OpenIssue`）の数で直接示さないのは、リポジトリが時刻を持たないためである。時刻ごとの状態と開いていた期間が合うこと（`Performance.Tracks`）を、測るときの前提として置く。

## まだ決めていないこと

- 範囲の最大（すべての利用者）と、環境の種類（ステージングなど）。今は範囲を入れ子の輪として持つだけで、どの輪がすべての利用者かを持たない。
- デプロイする役割をモデルに持つか。今はデプロイする役割がなく、範囲を絞って出す決まりは開発者が受け持つ。
- デプロイの依頼の文書。[デプロイの承認者](../DeployApprover/deploy-approver.md)が読む部分と役割は定めたが、PR の文書にあたる、デプロイの依頼の文書とその書き手は、まだ持たない。
- 狭い範囲で出した結果の良し悪しを、承認者がどう判断するか。
- 承認を実行しても、解決されたものが解決されたまま残ること。履歴は積むだけなので成り立つ見込みだが、定理にしていない。
- 親のブランチにだけ入った段階の閉じた子を、割り直しで済んだ子として残すこと。割り直し（`Task.Plan.Resplit`）を当てる Requestor とプロジェクトマネージャーは、子が済んだか（`Issue.DoneAt`）を main の成果物（`Repository.artifact`）で決めるので、この段階の子は済んだ子に数えられるとは限らず、Lean はこれを保証しない。
- 作業の記録が出来事として持たない時刻（Issue が開いた・取り込まれた・main に届いた）を、記録に足すか。今は流れ（`Performance.Flow`）に外から与える。出し直しを記録にどう残すかも、決まっていない。
- 区切りの出来事の時刻の順を、記録の決まりにするか。今は測るときの前提（`Performance.Flow.Ordered`）である。
- 人の仕事を記録にどう残すか。今は、どのモデルが人かを外から与える（`Performance.times`）。
- 片付いていない流れの待ちを、どう測るか。

## 現在の断面と Issue・PR の記録をたどる

- リポジトリの記録（Issue・PR・承認）は、断面の移り変わりを持つ。断面のドキュメントは今の断面だけを書き、経緯や決定の記録を持たない（`Artifact.DocumentsCurrent`、[成果物](../Artifact/artifact.md)）。今の仕様は、記録をさかのぼらずに、断面のドキュメントで読める（`Artifact.SpecInGenres`）。
- どの Issue のためのブランチかは、ブランチではなく、その Issue に応える PR が持つ（[PR](../PullRequest/pull-request.md)）。ブランチは、develop のように Issue と関係なく生きることもあるためである。
- 決まりと一貫していることは条件の段（`Accepts`）、ブランチの逸脱は逸脱＋理由の段（`Admits`）にある（[規則の強さ](../../Discipline/discipline.md)）。ブランチの逸脱の理由は、それを運ぶ PR の逸脱になる（[PR](../PullRequest/pull-request.md) の「既定路線と逸脱」）。
- 見積もりを超えない PR だけを積み重ねれば、リポジトリの費用は直前の PR の既定路線を超えない（[既定路線と逸脱](../Deviation/deviation.md)）。
- マージの条件に正しさは求めない。逸脱があれば PR が理由を示し、受け入れるかは承認で判断する。
- このモデルのブランチを GitHub でどう実現するかは、[このモデルと GitHub](../GitHub/github.md)で述べる。
- Issue の本文の今の内容は、Issue とは別に持つ。Issue の書き換え（`Repository.rewrite`）と Issue を足すこと（`Repository.addIssue`）は本文を変えず、本文が Issue に合わなければ、Requestor が書き直す（`Repository.describe`、[Requestor](../Requestor/requestor.md)・[プロジェクトマネージャー](../ProjectManager/project-manager.md)）。

## Lean で読むもの

- `Branch.lean`：`Branch.Role`・`Branch.Origin`・`Branch.Incoming`・`Branch.Event`・`Branch`・`Branch.artifact`・`Branch.artifactAt`・`Branch.merged`・`Branch.incomings`・`Branch.Closed`・`Branch.Consistent`・`Branch.record`・`Branch.resolutions`・`Branch.ResolutionsSound`・`Branch.Rooted`・`Branch.ClosedLast`・`Branch.Protected`・`Branch.WellFormed`
- `Model.lean`：`Repository.Repair`・`Repository.Defect`・`Repository.Result`・`Artifact.Suite`・`Repository.Run`・`Repository.Run.Sourced`・`Repository.Recordable`・`Repository.record`・`Repository.Recorded`・`Repository.Deployment`・`Repository.Deployment.Approval`・`Repository.Deployment.Approved`・`Repository.deployed`・`Repository.Forked`・`Repository.Based`・`Repository.DeployedFromMain`・`ParentPullRequest.Fits`・`Repository.Sourced`・`Repository.ParentBranch`・`Repository.Paired`・`Repository.WellFormed`・`Repository.Carries`・`Repository.Justified`・`Repository.BranchJustified`・`Repository.incoming?`・`Repository.execute`・`Repository.OpenPullRequest`・`Repository.Integrated`・`Repository.Discarded`・`Repository.Merged`・`Repository.artifact`・`Repository.Consistent`・`Repository.Reaches`・`Repository.Resolved`・`Repository.OpenIssue`・`Repository.RefactoringMerged`
- `Deploy.lean`：`Repository.deployRequest`・`Repository.deploy`・`Repository.Live`・`Repository.Exposed`・`Repository.Deployment.LiveAt`・`Repository.LiveAt`・`Repository.ExposedAt`・`Repository.Deployment.TriedNarrower`・`Repository.Deployment.Staged`・`Repository.Staged`
- [デプロイの承認者](../DeployApprover/deploy-approver.md)の `Model.lean`：`Repository.Deployment.liveBehaviors`・`Repository.Deployment.added`・`Repository.Deployment.removed`・`Repository.Deployment.SameSection`・`Repository.Run.Reused`・`Repository.Run.reused`・`TestDesign.Target.CoversBehavior`・`Repository.Deployment.reusedExposed`・`Repository.Deployment.qaRun`・`Repository.Deployment.qaSameSection`・`Repository.Deployment.qaReused`・`Repository.Deployment.qaReusedExposed`・`Repository.Deployment.unobservable`・`Repository.Deployment.Approver.Question.*`・`Repository.Deployment.Approver.Part`・`Repository.Deployment.Approver.Part.topic`・`Repository.Deployment.Approver.parts`・`Repository.Deployment.Approver.purpose`・`Repository.Deployment.approver`
- `Performance.lean`：`Performance.Wait`・`Performance.Round`・`Performance.Flow`・`Performance.Round.rework`・`Performance.Round.review`・`Performance.Round.Ordered`・`Performance.Flow.Ordered`・`Performance.Flow.wait`・`Performance.Flow.workLeadTime`・`Performance.Flow.resolutionLeadTime`・`Performance.refersIssue`・`Performance.isReturn`・`Performance.replyWaitsFrom`・`Performance.replyWaits`・`Performance.events`・`Performance.worksOn`・`Performance.returnCount`・`Performance.Flow.Agrees`・`Performance.DoneOn`・`Performance.Flow.Ends`・`Performance.waitTotal`・`Performance.Bottleneck`・`Performance.Span`・`Performance.Flow.span`・`Performance.Span.OpenAt`・`Performance.wip`・`Performance.Span.lengthWithin`・`Performance.Tracks`・`Performance.Day`・`Performance.Period`・`Performance.Band`・`Performance.Calendar`・`Performance.Group`・`Performance.group`・`Performance.inGroup`・`Performance.elapsed`・`Performance.replyWait`・`Performance.Times`・`Performance.times`・`Performance.replyWaitsByBand`
- [作業の記録](../Activity/activity.md)の `Model.lean`：`Activity.Log`
