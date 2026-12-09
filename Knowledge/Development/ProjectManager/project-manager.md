---
type: concept
title: プロジェクトマネージャー
description: リポジトリに正しい変更が入り、仕事が正しいプロセスで行われているかを見張る。リポジトリが変わる一歩ごとに決まりを確かめ、破れていれば受け持ちの役割に手当てを求める。必要なルールを導入する。
tags: [development, project-manager, process]
sources:
  - resource: ./Model.lean
  - resource: ../Split/Model.lean
  - resource: ../Repository/Deploy.lean
  - resource: ../Repository/DeployApprover.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-09T00:00:00Z" }
---

# プロジェクトマネージャー

プロジェクトマネージャー（`ProjectManager`）は、リポジトリに正しい変更が入っているか、仕事が正しいプロセスで行われているかを見張る。[承認者](../PullRequest/pull-request.md)が一つの PR をその時点で受け入れるかを判断するのに対し、プロジェクトマネージャーは、取り込まれ続けた結果を流れ全体で見る。

## Lean で読むもの

`Model.lean` に、次の順で置いている。見張る決まりは、決まりの名前の順に一行ずつ並べ、括弧に受け持ちを書く。手当てを求める定理は、`ProjectManager` のあとに同じ順で置き、その決まりの行に書く。決まりを足すときは、名前で決まる場所に行を足す。

- リポジトリが変わる一歩：`Repository.rewrite`・`Repository.addIssue`・`Repository.describe`・`Repository.Step`（承認されたデプロイ `Repository.deploy` を含む）
- 見張る決まりの型：`ProjectManager.Owner`・`ProjectManager.Norm`
- 見張る決まり：
  - CI が通っていた（承認者）：`ProjectManager.Norm.ciPassed`・`ProjectManager.Watches.asks_approver_of_ci_not_passed`
  - 設計ルールに適合し続けている（開発者）：`ProjectManager.Norm.conforms`・`ProjectManager.Watches.asks_developer_of_not_conforms`
  - Issue の構造が健全（Requestor）：`Repository.Healthy`・`ProjectManager.Norm.healthy`・`ProjectManager.Watches.asks_requestor_of_unhealthy`
  - leaf の Issue の本文が Issue を表す（Requestor）：`ProjectManager.Norm.issueDescribes`・`ProjectManager.Watches.asks_requestor_of_no_zone`
  - 区域が重なる開いた Issue は、どちらかがもう一方を待つ（Requestor）：`Issue.Descends`・`Repository.IsRoot`・`Repository.Root`・`Repository.RootPrecedes`・`Repository.RootOrdered`・`Repository.WaitsFor`・`Repository.OverlapOrdered`・`ProjectManager.Norm.overlapOrdered`・`ProjectManager.Watches.asks_requestor_of_overlap`
  - いつもの PR の文書が PR を表す（承認者）：`ProjectManager.Norm.pullRequestDescribes`・`ProjectManager.Watches.asks_approver_of_no_estimate`
  - 見込みが外れたら割り方を見直している（Requestor）：`Repository.Reconsidered`・`ProjectManager.Norm.reconsidered`・`ProjectManager.Watches.asks_requestor_of_better_resplit`
  - 先にリファクタリングを置いている（Requestor）：`Issue.RefactoringFirst`・`ProjectManager.Norm.refactoringFirst`・`ProjectManager.Watches.asks_requestor_of_no_refactoring`
  - 引き受けなかった要件に行き先がある（Requestor）：`Repository.Rehomed`・`Repository.rehomed_of_not_rescoped`・`ProjectManager.Norm.rehomed`
  - 親のブランチは振り返っている（Requestor）：`Repository.Retrospected`・`ProjectManager.Norm.retrospected`
  - 逸脱の理由が妥当（承認者）：`AnyPullRequest.reasons`・`ProjectManager.Norm.soundReasons`・`ProjectManager.Watches.asks_approver_of_unsound`
  - 範囲を絞って出している（開発者）：`ProjectManager.Norm.staged`・`ProjectManager.Watches.asks_developer_of_unstaged`
- 少なくとも見張る決まり：`ProjectManager.Norm.base`
- プロジェクトマネージャー：`ProjectManager`・`ProjectManager.Watches`・`ProjectManager.Responds`
- ルールの導入：`ProjectManager.introduce`・`ProjectManager.introduce_norms`・`Rule.Basis.InSpec`・`ProjectManager.RuleIssue`

## 見張る決まりと受け持ち

- 受け持ちは、[Requestor](../Requestor/requestor.md)・[開発者](../Developer/developer.md)・承認者（[PR](../PullRequest/pull-request.md)・[デプロイ](../Repository/repository.md)）のどれかである。
- 決まりは、設計ルール（ソースが従う決まり）と区別して、リポジトリの決まりと呼ぶ。
- PR の文書は、承認者が一つずつ読んで確かめる。それでも見積もりのない文書が承認され続けたので、流れ全体でも見張る。見積もりの値が妥当かは問わず、承認者がその場で判断する。親の PR・破棄の PR の文書は、まだ見張らない。
- 逸脱が理由を持つこと（`Admits`）は承認の前に問う。理由が妥当かは承認者がその場で判定するだけなので、プロジェクトマネージャーが取り込まれたあとにも問う。
- プロジェクトマネージャーは、決まりが破れていても自分では直さず、受け持ちに手当てを求める。Requestor は、求められたら手当て（分解する・詰める・前提の Issue を立てる・書き換える・本文を書き直す）で Issue を直す（`Requestor.Responds`）。
- 取り込みもデプロイも、事前に止めるのは承認者の仕事で、プロジェクトマネージャーは事後に見つけて手当てを求める。デプロイは戻せないので、承認されたデプロイだけが一歩（`Repository.Step`）になり、承認がないことは見張る決まりにしない。破れた状態を表せないためである。
- Issue の書き換え（`Repository.rewrite`）と Issue を足すこと（`Repository.addIssue`）は、本文を変えない。書き換えたあとや足したあとに本文が合わなければ、プロジェクトマネージャーが事後に見つけ、Requestor が本文を書き直す（`Repository.describe`）。本文の書き直しは Issue を変えないので、確かめる時点（`Repository.Step`）にしない。
- デプロイは確かめる時点（`Repository.Step`）にする。範囲を絞って出したか（`Repository.Staged`、[リポジトリ](../Repository/repository.md)）は、デプロイでだけ破れるためである。デプロイする役割はモデルにないので、変更を絞れる形で作り出し、外に出す開発者が受け持つ。決まりが問う振る舞いは、どれも、デプロイの承認者が出す前に読む（`Repository.Deployment.mem_added_or_removed`）ので、破れは、承認者が出す前に止められる。

## リファクタリングのタイミング

乱れた区域に変更を重ねると、エントロピーが積み上がり、読む費用が増え続ける。リファクタリングはエントロピーを増やさず（`PullRequest.Refactors.entropy_le`、[リファクタリング](../Refactoring/refactoring.md)）、先に入れると後の変更の既定路線の費用が下がる。そこで、エントロピーがある区域の変更の前に、リファクタリングを置く。置かない理由は、Issue の前提の節で伝える。

この決まりには、[割り方](../Split/split.md)の費用の裏づけがある。区域に触れる変更の子が二つ以上なら、先にリファクタリングを置くと割り方の費用が真に下がる。一つだけなら費用は変わらないので、その子の PR で整えればよく、それが置かない理由になる。

## 見込みが外れたときの割り直し

[割り方](../Split/split.md)の費用は、割る時点の見込みである。やってみて初めて分かることもあり、それを逸脱として正直に出すのは健全である。大事なのは、子の PR で分かったこと（`PullRequest.Unforeseen`）を、まだ開いている兄弟の割り方に返すことである。そこで、見込みを外れた子の PR を持つ親 Issue は、今の断面で割り方を見直し、辞書式に真に良い割り直し（`Task.Plan.Resplit`）がない状態にする。比べ方は[割り方](../Split/split.md)と同じく、外の巻き込み、中の巻き込み、人が払う費用の順である（`Task.Plan.SplitNoWorse`）。人が払う費用が下がらなくても、取り返しのつかなさを下げる割り直しが残っていれば、見直していない。重みをつけて足さないので、前の段を真に下げる割り直しは、後の段が上がっても、真に良い。

比べる相手は、同じ親のどの健全な割り方でもなく、済んだ子を残す割り直しに限る。済んだ子は取り消せないので、それを捨てる割り方には届かないことがあり、決まりを満たせなくなるためである。辞書式に最小の割り直しを当てれば、いつも満たせる（`Task.Plan.exists_resplit_best`）。

割り方を比べるため、プロジェクトマネージャーは、開発者たちの物差しのほかに、自動の証拠と要求の言葉を持つ。

## 区域が重なる Issue

並行で進めた仕事は、区域が重なるとぶつかる。区域が分かれていた組だけがぶつからなかった。そこで、区域が重なる開いた leaf の Issue の組は、どちらかがもう一方を待つ（`Repository.OverlapOrdered`）。待たせるのは Issue の構造の書き換えなので、[Requestor](../Requestor/requestor.md) が受け持つ。

待つ相手は、`main` に入る単位で読む（`Repository.WaitsFor`）。

| 組 | 待つ相手 | 理由 |
| --- | --- | --- |
| 同じ親の子 | 相手の leaf | 同じ親のブランチに入る |
| 同じ木で、親が違う | 共通の親の子のうち、それぞれを含むもの | その子どうしが、共通の親のブランチに入る |
| 木が違う | 根どうし | 二つの木は、根の親の PR で `main` に入ってぶつかる |

木が違う組では、leaf が相手の根を待つのでなく、根が相手の根を待つ。木の外の Task を待つ子は、前提が閉じていない（`Task.Plan.PrerequisitesClosed`）ので、その子のほかに進められる子がなくなると、親の健全さを崩すためである。根どうしで待つと、`main` に入る順番が決まり、衝突を解くのは後から入る根の親の PR（衝突の解消の節）に決まる。どちらの親の PR も「衝突の解消：なし」で出て、後から気づく取り違えは、これでなくなる。ただし、親の違う leaf の作業が並行で進むこと自体は防がない。衝突を防ぐのではなく、解く場所と順番を決める。

一つの親の中では、[割り方](../Split/split.md)の費用の裏づけがある。区域が重なる並行な子を順番に並べると、衝突の費用が減り、割り方の費用は真に下がる。

## ルールの導入

- 見張る決まりが足りないと分かれば（同じ破れがくり返されるなど）、プロジェクトマネージャーが決まりを足す。足しても、それまでの決まりは見張り続ける。
- 断面に設計ルールが足りないと分かれば、その変更を明示的に求める Issue を書く。設計ルールは、明確な要請があるときだけ変える（`PullRequest.RulesRequested`、[PR](../PullRequest/pull-request.md)）ので、導入もその道を通る。導入する設計ルールは、要件か制約を出どころに持つ。

## まだ決めていないこと

- 親の違う組で、衝突そのものを防ぐこと。leaf が相手の根を待てば防げるが、木の外を待つ子を許すように、計画の健全さを広げる必要がある。
- 根どうしの順番に循環がないこと（`Repository.RootsAcyclic`）を、見張る決まりにするか。今は、待たせる手当てが循環を生まないことだけを示している。

## 扱わないこと

- 日程や人の割り当て。このモデルには時間がない。
