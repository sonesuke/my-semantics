---
type: concept
title: プロジェクトマネージャー
description: リポジトリに正しい変更が入り、仕事が正しいプロセスで行われているかを見張る。リポジトリが変わる一歩ごとに決まりを確かめ、破れていれば受け持ちの役割に手当てを求める。必要なルールを導入する。
tags: [development, project-manager, process]
sources:
  - resource: ./Model.lean
  - resource: ../Split/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-09T00:00:00Z" }
---

# プロジェクトマネージャー

プロジェクトマネージャー（`ProjectManager`）は、リポジトリに正しい変更が入っているか、仕事が正しいプロセスで行われているかを見張る。[承認者](../PullRequest/pull-request.md)が一つの PR をその時点で受け入れるかを判断するのに対し、プロジェクトマネージャーは、取り込まれ続けた結果を流れ全体で見る。

## Lean で読むもの

`Model.lean` に、次の順で置いている。

- リポジトリが変わる一歩：`Repository.rewrite`・`Repository.addIssue`・`Repository.describe`・`Repository.Step`
- 見張る決まり：`Repository.Healthy`・`Repository.Rehomed`・`Repository.rehomed_of_not_rescoped`・`Repository.Retrospected`・`ProjectManager.Owner`・`ProjectManager.Norm`・`ProjectManager.Norm.healthy`・`ProjectManager.Norm.rehomed`・`ProjectManager.Norm.retrospected`・`ProjectManager.Norm.conforms`・`ProjectManager.Norm.ciPassed`・`AnyPullRequest.reasons`・`ProjectManager.Norm.soundReasons`・`Issue.RefactoringFirst`・`ProjectManager.Norm.refactoringFirst`・`Repository.Reconsidered`・`ProjectManager.Norm.reconsidered`・`ProjectManager.Norm.pullRequestDescribes`・`ProjectManager.Norm.issueDescribes`・`ProjectManager.Norm.base`
- プロジェクトマネージャー：`ProjectManager`・`ProjectManager.Watches`・`ProjectManager.Responds`・`ProjectManager.Watches.asks_requestor_of_unhealthy`・`ProjectManager.Watches.asks_developer_of_not_conforms`・`ProjectManager.Watches.asks_approver_of_ci_not_passed`・`ProjectManager.Watches.asks_approver_of_unsound`・`ProjectManager.Watches.asks_requestor_of_no_refactoring`・`ProjectManager.Watches.asks_requestor_of_cheaper_resplit`・`ProjectManager.Watches.asks_approver_of_no_estimate`・`ProjectManager.Watches.asks_requestor_of_no_zone`
- ルールの導入：`ProjectManager.introduce`・`ProjectManager.introduce_norms`・`Rule.Basis.InSpec`・`ProjectManager.RuleIssue`

## 見張る決まりと受け持ち

| 決まり | 受け持ち |
| --- | --- |
| Issue の構造が健全である | [Requestor](../Requestor/requestor.md) |
| 範囲を変えてマージされた PR の、引き受けなかった要件に行き先がある | Requestor |
| 上へ取り込まれた親のブランチは、振り返っている | Requestor |
| 断面が、設計ルールに適合し続けている | [開発者](../Developer/developer.md) |
| 取り込まれた PR は、どれも CI が通っていた（`PullRequest.CI.Passed`） | 承認者 |
| 承認された PR の逸脱の理由は、どれも妥当である（`Justification.Sound`） | 承認者 |
| エントロピー（`Artifact.entropy`）がある区域の変更の Issue は、先にリファクタリングを待つか、置かない理由を持つ | Requestor |
| 見込みを外れた子の PR を持つ、済んでいない親 Issue には、割り方の費用が真に小さくなる割り直しがない | Requestor |
| 承認されたいつもの PR の文書は、どれもその PR を表す（`PullRequest.Describes`） | 承認者 |
| 開いている leaf の Issue の本文は、どれもその Issue を表す（`Issue.Leaf.Describes`、区域を含む） | Requestor |

- 決まりは、設計ルール（ソースが従う決まり）と区別して、リポジトリの決まりと呼ぶ。
- PR の文書は、承認者が一つずつ読んで確かめる。それでも見積もりのない文書が承認され続けたので、流れ全体でも見張る。見積もりの値が妥当かは問わず、承認者がその場で判断する。親の PR・破棄の PR の文書は、まだ見張らない。
- 逸脱が理由を持つこと（`Admits`）は承認の前に問う。理由が妥当かは承認者がその場で判定するだけなので、プロジェクトマネージャーが取り込まれたあとにも問う。
- プロジェクトマネージャーは、決まりが破れていても自分では直さず、受け持ちに手当てを求める。Requestor は、求められたら手当て（分解する・詰める・前提の Issue を立てる・書き換える・本文を書き直す）で Issue を直す（`Requestor.Responds`）。
- 取り込みを事前に止めるのは承認者の仕事で、プロジェクトマネージャーは事後に見つけて手当てを求める。
- Issue の書き換え（`Repository.rewrite`）と Issue を足すこと（`Repository.addIssue`）は、本文を変えない。書き換えたあとや足したあとに本文が合わなければ、プロジェクトマネージャーが事後に見つけ、Requestor が本文を書き直す（`Repository.describe`）。本文の書き直しは Issue を変えないので、確かめる時点（`Repository.Step`）にしない。

## リファクタリングのタイミング

乱れた区域に変更を重ねると、エントロピーが積み上がり、読む費用が増え続ける。リファクタリングはエントロピーを増やさず（`PullRequest.Refactors.entropy_le`、[リファクタリング](../Refactoring/refactoring.md)）、先に入れると後の変更の既定路線の費用が下がる。そこで、エントロピーがある区域の変更の前に、リファクタリングを置く。置かない理由は、Issue の前提の節で伝える。

この決まりには、[割り方](../Split/split.md)の費用の裏づけがある。区域に触れる変更の子が二つ以上なら、先にリファクタリングを置くと割り方の費用が真に下がる。一つだけなら費用は変わらないので、その子の PR で整えればよく、それが置かない理由になる。

## 見込みが外れたときの割り直し

[割り方](../Split/split.md)の費用は、割る時点の見込みである。やってみて初めて分かることもあり、それを逸脱として正直に出すのは健全である。大事なのは、子の PR で分かったこと（`PullRequest.Unforeseen`）を、まだ開いている兄弟の割り方に返すことである。そこで、見込みを外れた子の PR を持つ親 Issue は、今の断面で割り方を見直し、もっと安い割り直し（`Task.Plan.Resplit`）がない状態にする。

比べる相手は、同じ親のどの健全な割り方でもなく、済んだ子を残す割り直しに限る。済んだ子は取り消せないので、それを捨てる割り方の費用には届かないことがあり、決まりを満たせなくなるためである。最も安い割り直しを当てれば、いつも満たせる（`Task.Plan.exists_resplit_least`）。

割り方の費用を測るため、プロジェクトマネージャーは、開発者たちの物差しのほかに、自動の証拠と要求の言葉を持つ。

## ルールの導入

- 見張る決まりが足りないと分かれば（同じ破れがくり返されるなど）、プロジェクトマネージャーが決まりを足す。足しても、それまでの決まりは見張り続ける。
- 断面に設計ルールが足りないと分かれば、その変更を明示的に求める Issue を書く。設計ルールは、明確な要請があるときだけ変える（`PullRequest.RulesRequested`、[PR](../PullRequest/pull-request.md)）ので、導入もその道を通る。導入する設計ルールは、要件か制約を出どころに持つ。

## 扱わないこと

- 日程や人の割り当て。このモデルには時間がない。
