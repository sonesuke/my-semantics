---
type: concept
title: プロジェクトマネージャー
description: リポジトリに正しい変更が入り、仕事が正しいプロセスで行われているかを見張る。リポジトリが変わる一歩ごとに決まりを確かめ、破れていれば受け持ちの役割に手当てを求める。リリースの前には品質保証の Issue を立ててきっかけを作り、必要なルールを導入する。
tags:
  - development
  - project-manager
  - process
sources:
  - resource: ./Model.lean
  - resource: ../Task/Resplit.lean
  - resource: ../Repository/Model.lean
  - resource: ../Repository/Deploy.lean
  - resource: ../DeployApprover/Model.lean
generated:
  by: google/gemini-4-neon
  at: "2026-12-19T09:58:25Z"
---

# プロジェクトマネージャー

プロジェクトマネージャー（`ProjectManager`）は、リポジトリに正しい変更が入っているか、仕事が正しいプロセスで行われているかを見張る。[PR の承認者](../PullRequestApprover/pull-request-approver.md)が一つの PR をその時点で受け入れるかを判断するのに対し、プロジェクトマネージャーは、取り込まれ続けた結果を流れ全体で見る。

## 見張る決まりと受け持ち

- 受け持ちは、[Requestor](../Requestor/requestor.md)・[開発者](../Developer/developer.md)・承認者（[PR](../PullRequestApprover/pull-request-approver.md)・[デプロイ](../DeployApprover/deploy-approver.md)）のどれかである。
- 決まりは、設計ルール（ソースが従う決まり）と区別して、リポジトリの決まりと呼ぶ。
- PR の文書は、承認者が一つずつ読んで確かめる。それでも見積もりのない文書が承認され続けたので、流れ全体でも見張る。見積もりの値が妥当かは問わず、承認者がその場で判断する。親の PR・破棄の PR の文書は、まだ見張らない。
- 逸脱が理由を持つこと（`Admits`）は承認の前に問う。理由が妥当かは承認者がその場で判定するだけなので、プロジェクトマネージャーが取り込まれたあとにも問う。
- プロジェクトマネージャーは、決まりが破れていても自分では直さず、受け持ちに手当てを求める。Requestor は、求められたら手当て（分解する・詰める・前提の Issue を立てる・書き換える・本文を書き直す）で Issue を直す（`Requestor.Responds`）。
- 取り込みもデプロイも、事前に止めるのは承認者の仕事で、プロジェクトマネージャーは事後に見つけて手当てを求める。デプロイは戻せないので、承認されたデプロイだけが一歩（`Repository.Step`）になり、承認がないことは見張る決まりにしない。破れた状態を表せないためである。
- Issue の書き換え（`Repository.rewrite`）と Issue を足すこと（`Repository.addIssue`）は、本文を変えない。書き換えたあとや足したあとに本文が合わなければ、プロジェクトマネージャーが事後に見つけ、Requestor が本文を書き直す（`Repository.describe`）。本文の書き直しは Issue を変えないので、確かめる時点（`Repository.Step`）にしない。
- デプロイは確かめる時点（`Repository.Step`）にする。範囲を絞って出したか（`Repository.Staged`、[リポジトリ](../Repository/repository.md)）は、デプロイでだけ破れるためである。デプロイする役割はモデルにないので、変更を絞れる形で作り出し、外に出す開発者が受け持つ。決まりが問う振る舞いは、どれも、デプロイの承認者が出す前に読む（`Repository.Deployment.mem_added_or_removed`）ので、破れは、承認者が出す前に止められる。

## リファクタリングのタイミング

乱れた作業領域に変更を重ねると、エントロピーが積み上がり、読む費用が増え続ける。リファクタリングはエントロピーを増やさず（`PullRequest.Refactors.entropy_le`、[リファクタリング](../Refactoring/refactoring.md)）、先に入れると後の変更の既定路線の費用が下がる。そこで、エントロピーがある作業領域の変更の前に、リファクタリングを置く。置かない理由は、Issue の前提の節で伝える。

この決まりには、[割り方](../Task/task.md)の費用の裏づけがある。作業領域に触れる変更の子が二つ以上なら、先にリファクタリングを置くと割り方の費用が真に下がる。一つだけなら費用は変わらないので、その子の PR で整えればよく、それが置かない理由になる。

## 見込みが外れたときの割り直し

[割り方](../Task/task.md)の費用は、割る時点の見込みである。やってみて初めて分かることもあり、それを逸脱として正直に出すのは健全である。大事なのは、子の PR で分かったこと（`PullRequest.Unforeseen`）を、まだ開いている兄弟の割り方に返すことである。そこで、見込みを外れた子の PR を持つ親 Issue は、今の断面で割り方を見直し、辞書式に真に良い割り直し（`Task.Plan.Resplit`）がない状態にする。比べ方は[割り方](../Task/task.md)と同じく、外の巻き込み、中の巻き込み、人が払う費用の順である（`Task.Plan.SplitNoWorse`）。人が払う費用が下がらなくても、取り返しのつかなさを下げる割り直しが残っていれば、見直していない。重みをつけて足さないので、前の段を真に下げる割り直しは、後の段が上がっても、真に良い。

比べる相手は、同じ親のどの健全な割り方でもなく、済んだ子を残す割り直しに限る。済んだ子は取り消せないので、それを捨てる割り方には届かないことがあり、決まりを満たせなくなるためである。辞書式に最小の割り直しを当てれば、いつも満たせる（`Task.Plan.exists_resplit_best`）。

割り方を比べるため、プロジェクトマネージャーは、開発者たちの物差しのほかに、自動の証拠と、使う人から見た言葉を持つ。

## 作業領域が重なる Issue

並行で進めた仕事は、作業領域が重なるとぶつかる。作業領域が分かれていた組だけがぶつからなかった。そこで、作業領域が重なる開いた leaf の Issue の組は、どちらかがもう一方を待つ（`Repository.OverlapOrdered`）。待たせるのは Issue の構造の書き換えなので、[Requestor](../Requestor/requestor.md) が受け持つ。

待つ相手は、二つの leaf がどの木にあるかで決まる（`Repository.WaitsFor`）。

| 組                 | 待つ相手                               | 理由                                       |
| ------------------ | -------------------------------------- | ------------------------------------------ |
| 同じ親の子         | 相手の leaf                            | 同じ親のブランチに入る                     |
| 同じ木で、親が違う | 共通の親の子のうち、それぞれを含むもの | その子どうしが、共通の親のブランチに入る   |
| 木が違う           | leaf 自身が相手の木の根を待つ          | 相手の根が済むまで、重なる作業に着手しない |

根が済んだか（`Issue.DoneAt`）は、提案した要件がすべて成果物に含まれ、リファクタリングならその作業も取り込まれたかで判定する。根の PR が `main` にマージされたことまでは保証しない。

例えば、親 A の子が親 B を待つとき、B が済むまでその子は着手できない（`Issue.WaitsForRoot.not_startable`）。A のほかの子は進められる。待つ子だけが残っても、[内部の前提](../Task/task.md)がそろっていれば、A の構造は健全である。

ここで B の子も A を待つと、どちらも進めない。途中の親がリポジトリに登録されていなくても、子孫から祖先へ、先に済む兄弟や根から後続へ、外部の根から待つ本人へと順番をたどり、循環がないことを見張る（`ProjectManager.Norm.waitsAcyclic`）。循環があれば Requestor に手当てを求める（`ProjectManager.Watches.asks_requestor_of_wait_cycle`）。

一つの親の中では、[割り方](../Task/task.md)の費用の裏づけがある。作業領域が重なる並行な子を順番に並べると、衝突の費用が減り、割り方の費用は真に下がる。

## リリースの前の品質保証

リリースの前の[品質保証](../QualityAssurance/quality-assurance.md)が、誰かが思い出したときだけ起きるのを避けるため、プロジェクトマネージャーがデプロイを求める断面について品質保証の [Issue](../Issue/issue.md) を立てる。出す前に止めるのは[デプロイの承認者](../DeployApprover/deploy-approver.md)の役割で、プロジェクトマネージャーは品質保証を始めるきっかけを作る。

| デプロイを求める断面の状態                            | プロジェクトマネージャーの動き | 例                                                               |
| ----------------------------------------------------- | ------------------------------ | ---------------------------------------------------------------- |
| 品質保証の Issue が解決されていないし、開いてもいない | 品質保証の Issue を立てる      | 前の断面で品質保証が済んだあと、新しい変更が入って断面が変わった |
| 品質保証の Issue が開いている                         | 新たには立てない               | すでにその断面について品質保証の Issue を立てたあと              |
| 品質保証の Issue が解決されている                     | 新たには立てない               | 狭い輪へ出した断面を、そのまま広い輪へ広げるとき                 |

- 開いている品質保証の Issue がどの断面を対象とするかは、[リポジトリ](../Repository/repository.md)が持つ本文の内容（`Repository.issueContent`）から読む。別の断面について開いている・解決されているだけでは、新しい断面の品質保証の代わりにならない。
- プロジェクトマネージャーはきっかけを作るだけで、品質保証の実施（`Repository.record`）も [PR](../PullRequest/pull-request.md) のマージ（`Repository.execute`）もしない。リポジトリへの操作（`ProjectManager.Action`）を Issue を立てることまでに限る（[規則の強さ](../../Discipline/discipline.md)の型の段）ため、実施の記録やマージの状態は変わらない。

## ルールの導入

- 見張る決まりが足りないと分かれば（同じ破れがくり返されるなど）、プロジェクトマネージャーが決まりを足す。足しても、それまでの決まりは見張り続け、リリースの前の品質保証のきっかけも作り続ける。
- 断面に設計ルールが足りないと分かれば、その変更を明示的に求める Issue を書く。設計ルールは、明確な要請があるときだけ変える（`PullRequest.RulesRequested`、[PR](../PullRequest/pull-request.md)）ので、導入もその道を通る。導入する設計ルールは、要件か制約を出どころに持つ。

## 扱わないこと

- 日程や人の割り当て。このモデルには時間がない。
- 品質保証を実施する担い手の役割の定義。

## Lean で読むもの

- `Model.lean`：`Repository.rewrite`・`Repository.addIssue`・`Repository.describe`・`Repository.Step`・`ProjectManager.Owner`・`ProjectManager.Norm`・`ProjectManager.Norm.ciPassed`・`ProjectManager.Norm.conforms`・`Repository.Healthy`・`ProjectManager.Norm.healthy`・`ProjectManager.Norm.issueDescribes`・`Issue.Descends`・`Repository.IsRoot`・`Repository.Root`・`Repository.RootPrecedes`・`Repository.RootOrdered`・`Task.Plan.waitKey`・`Repository.WaitStep`・`Repository.WaitsAcyclic`・`ProjectManager.Norm.waitsAcyclic`・`Issue.WaitsForRoot`・`Repository.WaitsFor`・`Repository.OverlapOrdered`・`ProjectManager.Norm.overlapOrdered`・`ProjectManager.Norm.pullRequestDescribes`・`Repository.Reconsidered`・`ProjectManager.Norm.reconsidered`・`Issue.RefactoringFirst`・`ProjectManager.Norm.refactoringFirst`・`Repository.Rehomed`・`ProjectManager.Norm.rehomed`・`Repository.Retrospected`・`ProjectManager.Norm.retrospected`・`AnyPullRequest.reasons`・`ProjectManager.Norm.soundReasons`・`ProjectManager.Norm.staged`・`ProjectManager.Norm.base`・`ProjectManager.Action`・`Repository.perform`・`ProjectManager`・`ProjectManager.Watches`・`ProjectManager.Responds`・`ProjectManager.TargetsArtifact`・`Repository.QualityAssuranceResolved`・`Repository.QualityAssuranceOpen`・`Repository.NeedsQualityAssurance`・`ProjectManager.Action.OpensQualityAssurance`・`ProjectManager.TriggersQualityAssurance`・`ProjectManager.introduce`・`ProjectManager.RuleIssue`
- [リポジトリ](../Repository/repository.md)の `Model.lean`：`Repository.record`・`Repository.Recorded`
- [リポジトリ](../Repository/repository.md)の `Deploy.lean`：`Repository.deployRequest`・`Repository.deploy`
