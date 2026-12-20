---
type: concept
title: PR
description: Issue に応えて、作った時点の成果物に対するファイルの変更と範囲を持ち、入れ先のブランチへの取り込みか破棄を提案して、承認を求めるもの。足りない部分を書かない PR は作れない。
tags:
  - development
  - pull-request
sources:
  - resource: ./Model.lean
  - resource: ../PullRequestApprover/Model.lean
  - resource: ./Genre.lean
  - resource: ./Writer.lean
  - resource: ../Deviation/Model.lean
  - resource: ./Parent.lean
  - resource: ./Discard.lean
  - resource: ../Repository/Model.lean
generated:
  by: google/gemini-4-neon
  at: "2026-12-19T09:58:25Z"
---

# PR

PR（`PullRequest`）は、[Issue](../Issue/issue.md) が伝える [Task](../Task/task.md) を引き受け、作った時点の成果物に対するファイルの変更と範囲を持ち、入れ先への取り込みか破棄を提案して、承認を求める。PR の書き手は[開発者](../Developer/developer.md)、読者は [PR の承認者](../PullRequestApprover/pull-request-approver.md)である。PR は、承認者が読む文書として書く（[情報伝達](../../Documentation/documentation.md)の考え方を当てはめる）。

## 既定路線と逸脱

PR は、変更の一つである（`PullRequest.change`、[既定路線と逸脱](../Deviation/deviation.md)）。既定路線で当てるのは Issue の変更要件と Issue の作業領域で、PR が引き受けた変更要件ではない。PR の逸脱（`PullRequest.deviations`）は、ほかのトピックから来る六つである。

| 逸脱                                                                                                         | 読む理由                     |
| ------------------------------------------------------------------------------------------------------------ | ---------------------------- |
| 範囲を変えた（`PullRequest.Rescoped`）                                                                       | 範囲を変えた理由             |
| 確かめない部分がある（[検証](../Verification/verification.md)・[適合の検査](../Conformance/conformance.md)） | 確かめない理由               |
| 見積もりを超えた（`PullRequest.OverEstimate`）                                                               | 実装の理由                   |
| ブランチの決まりから外れた（`PullRequest.BranchDeviation`、[リポジトリ](../Repository/repository.md)）       | ブランチの逸脱の理由         |
| 理由つきの写しを入れた（`PullRequest.CopyDeviation`、[成果物](../Artifact/artifact.md)）                     | 写しを入れた、その時点の理由 |
| 作業領域の外に触れた（`PullRequest.OutOfWorkArea`、[Issue](../Issue/issue.md)）                              | 作業領域の外に触れた理由     |

- どの逸脱も、本文が持たなければ PR を作れない（書かずに済ませられない）。逸脱があれば、PR の文書には逸脱の理由の節があり、それを読む費用が承認の費用に加わる。
- 写しのそばの理由は「そうあり続ける理由」、PR の理由は「その時点の理由」で、二つは別の事実である。
- 見積もりは、超えたかどうかにかかわらずいつも問う。基準を大きく書けば理由を書かずに済むので、水増しを確かめられるようにするためである。

## 書き方の決まり

PR の文書は、要約・判断してほしいこと・範囲・変更・検証・逸脱の理由の順に並べる（`PullRequest.genre`）。

- 判断してほしいことを要約の直後に置くのは、承認者が何を判断するために読むのかを先に知らせるため。
- 引き受けなかったもの・足したもの・確かめなかったものがなくても、ないことを伝える。
- 表のセルは短く書き、補足は表の外に出す。検証では CI の結果を書き写さない。
- 検証の節では、変えた振る舞いに対応する[検査設計](../QualityAssurance/quality-assurance.md)の項目（CI と AI が実行するもの）、変更後の要件の論証、設計ルールへの適合を確かめた・確かめないの状態つきで示す。AI の実動作を証拠に使うときは、何を動かし、何を観測し、仕様のどこと照らしてどう判定したかの記録と、実装した者からの独立が分かるようにする（[検証](../Verification/verification.md)）。ユースケースの畳み込みの照合と、加えた外から見える振る舞いの人による確かめは品質保証へ移したため、PR の検証の節では求めない。
- 節をまたいでは、Issue と同じ語を使い、言い直さない。
- PR や Issue を番号（`#123`）で参照する節は、番号の中身が見えるように書く（`PullRequest.NumbersShown`）。番号はリンクになるので、やめずに使う。GitHub の表示は、書く場所で次のように違う。

| 書き方                        | 箇条書きの中                   | 地の文・表の中     |
| ----------------------------- | ------------------------------ | ------------------ |
| `#123`                        | 題に展開される（文の途中でも） | 番号のリンクのまま |
| `[#123](URL)`（明示のリンク） | 番号のリンクのまま             | 番号のリンクのまま |

## いつもの PR と親の PR の比べ方

PR は、いつもの PR・親の PR・破棄の PR の選言（`AnyPullRequest`）である。破棄の PR は、ブランチを取り込まずに閉じる。閉じるときも PR を伴わせるのは、捨てる判断にも、理由と読む人を要るようにするためである。

|                      | いつもの PR                                            | 親の PR                                                          |
| -------------------- | ------------------------------------------------------ | ---------------------------------------------------------------- |
| 応える Issue         | leaf の Issue                                          | 子を持つ Issue                                                   |
| 正しさの根拠         | 検証（確かめたか・確かめない理由）                     | 子と承認された PR の表と、衝突の解消                             |
| 文書の働き           | 要約・判断してほしいこと・範囲・変更・検証・逸脱の理由 | 要約・判断してほしいこと・範囲・衝突の解消・振り返り・逸脱の理由 |
| 承認者が判断すること | 正しさ、理由と見積もりの妥当さ、要求の価値             | 子が親を覆うか、衝突の解消の妥当さ、取りこぼしの行き先           |

- 中身を承認するのは、それが生まれたブランチの PR で、一度だけ。子のファイルの変更・見積もり・検証は子の PR で承認済みなので、親の PR は判断し直さない。
- アップデートで衝突を解くと、どの子の PR にもない中身（衝突の解消）が入る。解消は、取り込んだブランチの変更で、git の性質どおり、そのブランチの PR が承認する。短命の統合ブランチなら、親の PR が承認する。
- 親の PR の文書に検証の節がないのは、省いたのではなく、根拠が範囲の表と衝突の解消に移ったためである。
- 親の PR は、出し元のブランチを名前で指し、ブランチの値は持たない。ブランチの履歴が親の PR を持つので、親の PR がブランチの値を持つと循環するためである（[リポジトリ](../Repository/repository.md)）。

## 承認の費用と ROI

[PR の承認者](../PullRequestApprover/pull-request-approver.md)は、これからソースを読む[開発者](../Developer/developer.md)たちのゲートキーパーで、承認者自身も開発者の一人として PR の文書を読む。承認の費用（`PullRequest.approvalCost`）は、承認者が PR の文書を読む費用（[読者](../../Documentation/Reader/reader.md)の `Reader.totalCost`）を当てはめたもので、ROI（`PullRequest.roi`）は、承認者が一度払うこの費用と、開発者たちが読むたびに減る費用を比べる。

## 設計ルールを変える PR と承認後の取り込み

- 設計ルールは、要件を実現するときの枠である。PR が設計ルールを変えるのは、Issue の変更要件が設計ルールの変更を求めているとき（`Task.ChangeRequest.ChangesRules`、[変更要件](../Task/task.md)）だけで、範囲を変えても理由があっても、要請のない変更は受け入れない。設計ルールを変えたくなったら、Issue を書き換えてからにする。

- PR の文書の種類は、[文書の種類](../../Documentation/Document/Genre/genre.md)の実例である。
- 承認された PR だけがリポジトリの履歴に入り、提案どおりに実行される（[リポジトリ](../Repository/repository.md)）。

## Lean で読むもの

- `Model.lean`：`PullRequest.CI`・`PullRequest.CI.Passed`・`PullRequest.Scope`・`PullRequest.BranchDeviation`・`PullRequest.CopyDeviation`・`PullRequest.Body.OutOfWorkArea`・`PullRequest.Body`・`PullRequest.Summary`・`PullRequest`・`PullRequest.task`・`PullRequest.result`・`PullRequest.Rescoped`・`PullRequest.OutOfWorkArea`・`PullRequest.Delivers`・`PullRequest.Resolves`・`PullRequest.Keeps`・`PullRequest.ChangesRules`・`PullRequest.RulesRequested`・`PullRequest.scopeAtoms`・`PullRequest.coveredAtoms`・`PullRequest.uncoveredAtoms`・`PullRequest.addedAtoms`・`PullRequest.Proposal`・`PullRequest.Approval`・`PullRequest.change`・`PullRequest.DefaultMinimalSource`・`PullRequest.EstimateAccurate`・`PullRequest.OverEstimate`・`PullRequest.deviations`・`PullRequest.Approver.Question.requested`・`PullRequest.NumbersShown`・`DiscardPullRequest`・`ParentPullRequest`・`ParentPullRequest.task`・`AnyPullRequest`・`AnyPullRequest.task?`・`AnyPullRequest.ci?`
- [PR の承認者](../PullRequestApprover/pull-request-approver.md)の `Model.lean`：`PullRequest.Approver.Question.*`・`PullRequest.Approver.parts`・`PullRequest.approver`・`PullRequest.ReadsAsApprover`・`PullRequest.approvalCost`・`PullRequest.roi`
- `Genre.lean`：`PullRequest.Move.*`・`PullRequest.genre`
- `Writer.lean`：`PullRequest.Describes`・`PullRequest.writer`
- `Parent.lean`：`ParentPullRequest.Approver.Question.*`・`ParentPullRequest.Approver.purpose`・`ParentPullRequest.approver`・`ParentPullRequest.Move.*`・`ParentPullRequest.genre`・`AnyPullRequest.approver`・`AnyPullRequest.genre`
- `Discard.lean`：`DiscardPullRequest.Approver.Question.*`・`DiscardPullRequest.Approver.purpose`・`DiscardPullRequest.approver`・`DiscardPullRequest.Move.*`・`DiscardPullRequest.genre`
