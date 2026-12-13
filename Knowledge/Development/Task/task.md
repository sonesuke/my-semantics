---
type: concept
title: Task
description: 一つの PR が受け持つ作業の単位。仕様を変える変更と、変えないリファクタリングに分かれる。変更要件が何をなぜ変えるかを定め、Task は前提と作業領域を持つ。構造化 Issue は Task の計画を伝える。計画の割り方は、取り返しのつかなさ（外の巻き込み・中の巻き込み）と人が払う費用の順に比べる。
tags: [development, task, dependency]
sources:
  - resource: ./Model.lean
  - resource: ./ChangeRequest.lean
  - resource: ./WorkArea.lean
  - resource: ./SplitCost.lean
  - resource: ./SplitCompare.lean
  - resource: ./Resplit.lean
  - resource: ./SplitActual.lean
  - resource: ../Developer/Model.lean
  - resource: ../PullRequest/Model.lean
  - resource: ../../InformationArchitecture/Map/Zone.lean
  - resource: ../Behavior/Model.lean
generated: { by: "openai/codex", at: "2026-12-06T00:00:00Z" }
---

# Task

なぜ注文を取り消せるようにしたいかは、変更要件のなぜに書く。取り消しの作業をいつ始められるかは、その Task の前提を見る。「注文を登録できること」がまだ取り込まれていなければ、取り消しの作業は待つ。送料の見積もりがその前提を持たなければ、先に始めてもよい。

[構造化 Issue](../Issue/issue.md) を読むときは、まず親と子の要件で、困りごとをどう分けたかを見る。次に Task の前提で、どの作業から始められるかを見る。親の [PR](../PullRequest/pull-request.md) では、子の成果を集めた上で、親の要件を満たしたかを確かめる。

## Lean で読むもの

- `Model.lean`：`Task`・`Task.Kind`・`Task.Plan`・`Task.changeRequest`・`Task.Refactoring`・`Task.Bundled`・`Task.GoodForm`・`Task.FormJustified`・`Task.Precedes`・`Task.Plan.Precedes`・`Task.BlockedAt`・`Task.DoneAt`・`Task.Plan.BlockedAt`・`Task.Plan.Covered`・`Task.Plan.StartableAt`・`Task.Plan.Acyclic`・`Task.Plan.PrerequisitesClosed`・`Task.Plan.ProgressingAt`・`Task.Plan.HealthyAt`・`Task.exposedChanges`・`Task.outerReach`
- `SplitCost.lean`：`Evidence.Covers`・`Task.addedBehaviors`・`Task.checkCost`・`Task.exposedCheckCost`・`Task.ForcedOutOfWorkArea`・`Task.Plan.OverrunExpected`・`Task.OffForm`・`Task.Plan.overrunCost`・`Task.Plan.deviationCost`・`Task.Plan.Ordered`・`Task.Plan.Parallel`・`Task.Plan.Conflicts`・`Task.Plan.conflictCount`・`Task.Plan.conflictCost`・`Task.Plan.refactoringCost`・`Task.Plan.childCost`・`Task.Plan.splitCost`
- `SplitCompare.lean`：`Task.Plan.outerReach`・`Task.Plan.waiters`・`Task.Plan.waiterCount`・`Task.Plan.innerReach`・`Task.Plan.SplitNoWorse`・`Task.Plan.SplitRival`・`Task.Plan.leastOuterReach`・`Task.Plan.OuterLeast`・`Task.Plan.leastInnerReach`・`Task.Plan.InnerLeast`・`Task.Plan.leastSplitCost`・`Task.Plan.outerExcess`・`Task.Plan.innerExcess`・`Task.Plan.splitEntropy`
- `Resplit.lean`：`Task.Plan.waitOn`・`Task.Plan.refactorFirst`・`Task.Plan.Resplit`・`Task.Plan.after`・`Task.Plan.replace`
- `SplitActual.lean`：`PullRequest.undertaken`・`PullRequest.checkedCost`・`PullRequest.Unforeseen`
- [Issue](../Issue/issue.md)の `Model.lean`：`Issue.taskPlan`
- [開発者](../Developer/developer.md)の `Model.lean`：`Developer`
- [振る舞い](../Behavior/behavior.md)の `Model.lean`：`Behavior.Exposed`
- `WorkArea.lean`：`Artifact.zonePlaces`・`Artifact.zoneSources`・`Artifact.outsideSources`・`Artifact.SameOutside`
- `ChangeRequest.lean`：`Artifact.ChangeRequest`・`Artifact.ChangeRequest.atoms`・`Artifact.ChangeRequest.Refined`・`Artifact.ChangeRequest.RequestWorded`・`Artifact.ChangeRequest.apply`・`Artifact.ChangeRequest.applySpec`・`Artifact.ChangeRequest.ChangesRules`・`Artifact.ChangeRequest.keep`
- [成果物](../Artifact/artifact.md)の `Diff.lean`：`Artifact.Files`・`Artifact.Diff`・`Behavior.Change`・`Behavior.changes`

## 断面の語と作業の語

作業が変更かリファクタリングかは、仕様（`Artifact.Spec`）を変えるかで決まる。何が仕様に入るかが決まっていないと、同じ作業の種類が定まらない。たとえば語の名前を変える作業は、語の決まりが設計ルールとして仕様に入るなら変更で、入らないならリファクタリングである。

そのため、断面に残るものと、作業とともに履歴に溶けるものは、別の語で呼ぶ。

| | 断面に残るもの | 作業とともに履歴に溶けるもの |
| --- | --- | --- |
| 守る条件 | 制約・設計ルール | 縛り（リファクタリングは仕様を変えない） |
| 求めるもの | 要件 | 変更要件（なぜを含む） |
| 始める条件・触る場所 | — | 前提・作業領域 |

- 作業に対する条件は「縛り」と呼び、「制約」とは呼ばない。
- Task の種類は「変更」と「リファクタリング」と呼ぶ（`Task.Kind`）。

## 先にリファクタリングする

「先にリファクタリングして、それから変更」は、よくある進め方である。でも、リファクタリングは要件を提案しないので、要件の前提だけでは、変更の Task をリファクタリングの後に置けない。そこで、計画は待つリファクタリングを別に持つ（`Task.Plan.waitsFor`）。

- 待つリファクタリングがまだ取り込まれていなければ、Blocked になる（`Task.Plan.blockedAt_of_waitsFor`）。
- 待つリファクタリングも計画の中で閉じていて、順番に循環がなければ、計画は進められる（`Task.Plan.progressingAt_of_acyclic`）。

## 作業の分け方

縦に分けるか、横に分けるかの例：

| | 横に分ける | 縦に分ける |
| --- | --- | --- |
| 例 | backend だけの Issue と、frontend だけの Issue | backend と、それを使う frontend を一つの Issue に |
| 要件の言葉 | 内部の振る舞いになりがち | 使う人から見た言葉で書ける |
| 実動作確認 | 使う人の立場では確かめられない | e2e で確かめられる |
| なぜとのつながり | 困りごとがどう解消するかが見えない | 満たせば困りごとの一部が解消する |
| 承認 | 承認しても、要件が満たされたかは分からない | 承認の時点で判断できる |

- 縦に分けると、変更は層をまたいで散らばる。ただ、要件に対しては、変更は一つの PR に固まっている。

束ねる単位の目安：

| 条件 | PR を作る人にとって | 承認する人にとって |
| --- | --- | --- |
| 変更が固まっている | 一度に作れる | 変更の表が短い |
| 実動作確認がしやすい | 一通りの確認で分かる | 検証の表が短い |

外れてよい理由の例（どれも、[開発者](../Developer/developer.md)たちがルールとソースを読む費用を下げる）：

| 外れ方 | 読む費用をどう下げるか |
| --- | --- |
| 設計ルールの変更 | ルールを覚える費用と、ソースを読む費用の釣り合いを変える |
| 共通の土台を先に作る | 同じ仕組みを機能ごとに作らずに済み、読むソースが減る |

- こうした Task の要件は、使う人から見た振る舞いを持たず、「ルールに適合する」といった命題になる。実動作での検証は、ビルドや CI になる。
- どの読む費用がどう下がるかを作業の理由として示すと、承認者は、既定の形から外れてよいかを判断できる。

## 割り方

[Issue](../Issue/issue.md) の割り方は、子の PR で人が払う認知負荷を決める。スループットを時間ではなく人の認知負荷で測る（処理量 / 人の認知負荷）と、[Requestor](../Requestor/requestor.md) と[プロジェクトマネージャー](../ProjectManager/project-manager.md)が直接回せるつまみは、割り方である。ただし、間違えたときに戻すのが高いもの、戻せないもの（取り返しのつかなさ）は、スループットより優先する。

### 正しさとうまさ

| | 段 | 中身 |
| --- | --- | --- |
| 正しいか | 条件 | 子が親の要件を覆い、進められる（`Task.Plan.HealthyAt`、[Task](../Task/task.md)） |
| うまいか | 程度 | 同じ親の別の健全な割り方より、辞書式に悪くない（外の巻き込みの超過、中の巻き込みの超過、割り方のエントロピーが小さい） |

ソースが設計ルールに適合するか（条件）と、読む費用・エントロピー（程度）の関係と同じ形である。ソースのエントロピー（`Artifact.entropy`、[開発者](../Developer/developer.md)）が、同じ仕様で達成できる最小の読む費用との差であるように、割り方のエントロピーは、同じ親で達成できる最小の割り方の費用との差である。ただし、比べる相手は、外と中の巻き込みが最小の割り方に限る。

| 段 | 超過 | 比べる相手 |
| --- | --- | --- |
| 外の巻き込み | `Task.Plan.outerExcess` | 同じ親のどの健全な割り方 |
| 中の巻き込み | `Task.Plan.innerExcess` | そのうち、外の巻き込みが最小のもの（`Task.Plan.OuterLeast`） |
| 人が払う費用 | `Task.Plan.splitEntropy` | そのうち、中の巻き込みも最小のもの（`Task.Plan.InnerLeast`） |

三つがどれも 0 であることが、どの相手とも辞書式に悪くないことである（`Task.Plan.splitEntropy_eq_zero_iff`）。取り返しのつかなさが最小でない割り方は、どれだけ安くても、割り方のエントロピーを正にしない（`Task.Plan.splitEntropy_pos_of_cheaper`）。

### 取り返しのつかなさを先に比べる

間違えたときに戻すのが高いもの、戻せないものは、人が払う費用より優先する。取り返しのつかなさには、二つある。

| | 何か | 戻せるか | 見込み方 |
| --- | --- | --- | --- |
| 外の巻き込み | 外から見える振る舞いの変化 | 戻せない。本番に出ると、利用者の操作やデータが残る | 子ごとに、外から見える振る舞いを加える・除く・変える数（`Task.outerReach`）。割り方では和（`Task.Plan.outerReach`） |
| 中の巻き込み | その子の上に積まれる子 | 戻すのが高い。待つ子が多いほど、間違えたときにやり直す子が増える | 子ごとに、その子を推移的に待つ子の数（`Task.Plan.waiterCount`）。割り方では和（`Task.Plan.innerReach`） |

リファクタリングは、仕様を変えないので、外を巻き込まない（`Task.outerReach_of_refactoring`）。外から見えるかは、[振る舞い](../Behavior/behavior.md)ごとに人が判定する（`Behavior.Exposed`）。

割り方は、外の巻き込み、中の巻き込み、人が払う費用の順に比べる（`Task.Plan.SplitNoWorse`）。重みをつけて足すと、人が払う費用を下げれば取り返しのつかなさが増える埋め合わせになってしまう。辞書式では、前の段が大きい割り方は、後の段でどれだけ小さくても、悪くないとは言えない（`Task.Plan.not_splitNoWorse_of_outerReach_lt`・`Task.Plan.not_splitNoWorse_of_innerReach_lt`）。段ごとの比べ方は、程度の規則（`NoWorse`、[規則の強さ](../../Discipline/discipline.md)）を前の段が同じときだけ次へ進むように重ねたものである。

子はどれもマージされれば外に出うるので、外の巻き込みは子ごとに数えて足す。層で割って、途中の子が外に出した振る舞いを後の子が変え直すと、そのぶん外の巻き込みが大きくなる。

### 外から見える振る舞いは人が確かめる

取り返しのつかなさを先に比べるのは、割り方どうしを比べるときだけではない。子ごとの人が確かめる費用（`Task.checkCost`）でも、外から見える振る舞いは、自動の証拠が含んでいても、人が実動作で確かめる分として数える。自動の証拠は、期待値をどう書いたかまでしか確かめないため（[検証](../Verification/verification.md)の「外から見える振る舞いは自動の証拠に任せない」）。

| 加える振る舞い | 自動の証拠が含む組み合わせ | 自動の証拠が含まない組み合わせ |
| --- | --- | --- |
| 外から見える | 数える | 数える |
| 外から見えない | 数えない | 数える |

そのため、自動の証拠をどれだけ足しても、人が確かめる費用は、外から見える加える振る舞いのすべての組み合わせを確かめる費用（`Task.exposedCheckCost`）より下がらない（`Task.exposedCheckCost_le_checkCost`）。自動の証拠だけで人が確かめる費用を 0 にできるのは、外を巻き込まない子に限る（`Task.checkCost_eq_zero_of_covers`）。加える振る舞いが外から見えれば、その子は外を巻き込むため（`Task.outerReach_pos_of_exposed`）。

### 例：レイヤーで割るか、操作の単位で割るか

ログイン画面に「送る」の操作を加える Issue を、二通りに割る。

| 割り方 | 作業領域の外 | 既定の形 | 人が確かめる |
| --- | --- | --- | --- |
| DB・API・画面の層で三つに割る | 触れにくい（作業領域が層に沿う） | 前の二つの子は、要件が内部の言葉になり外れる | 「送る」を加える子だけが確かめる |
| 操作「送る」を一つの子にする | 作業領域が層をまたぐなら触れうる | 外れない | 「送る」を加える子が確かめる |

逸脱のうち作業領域の外だけを数えると、層で割るほうが良く見える。既定の形と人が確かめる費用まで数えて、はじめて比べられる。

### 作業領域が重なる並行な子の衝突

並行して進めた子の作業領域が重なると、あとから入る子の PR で衝突を解く。子ごとの費用だけを数えると、作業領域の重なる子を並行させても、順番に並べても、同じ費用に見える。そこで、子の組ごとに衝突を数える。

| 子の組 | 衝突の費用 |
| --- | --- |
| 作業領域が重なり（`Map.Zone.Overlaps`、[地図](../../InformationArchitecture/Map/map.md)）、どちらももう一方の後に来ない | あり |
| 作業領域が重ならない | なし |
| 一方がもう一方の後に来る（`Task.Plan.Precedes` をたどって） | なし |

作業領域が重なる並行な二つの子の一方を、もう一方の後に来るように書き換えると、その組の衝突が消え、ほかの組の衝突は増えないので、割り方の費用は真に下がる。待たせ方は、先の子が変更なら、待たせる子の前提にその要件を足し（`Task.Plan.splitCost_replace_after_lt`）、先の子がリファクタリングなら、待つリファクタリングに足す（`Task.Plan.splitCost_replace_waitOn_lt`）。これが、[プロジェクトマネージャー](../ProjectManager/project-manager.md)の見張る、作業領域が重なる開いた Issue を待たせる決まりの、費用の裏づけになる。

ただし、待たせた子は先の子の上に積まれるので、中の巻き込みは増えうる。そのため、この書き換えは辞書式に悪くならないとは限らず、割り直し（`Task.Plan.Resplit`）とは限らない。作業領域が重なる開いた Issue を待たせる決まり（`Repository.OverlapOrdered`）は条件の段の規則で、条件の段の規則は、程度で比べる規則より先に立つ。条件の規則を取り戻す手当ては、割り直しの規則（取り返しのつかなさを増やさない）に縛られない。[Requestor](../Requestor/requestor.md) の待たせる手当ては、割り直しではなく、決まりを取り戻す分解の手当てとして、健全さを保ち、費用を真に下げる（`Requestor.splits_replace_after`）。

### 見積もりの超過を読む費用で数える

見積もりの超過は、理由を書いて読む費用ではなく、作業領域のエントロピー分の読む費用で数える。理由で数えると、超過の重さが作業領域の乱れ方によらず、リファクタリングの子の費用もただになるので、先にリファクタリングを置く効き目を大きく見積もりすぎる。読む費用で数えると、リファクタリングの子も作業領域を一度読む費用を払う。

そのため、作業領域 z にエントロピー e がある断面で、z に触れる変更の子 k 個の先頭にリファクタリングを置くと、割り方の費用は (k − 1)·e だけ動く。

| 触れる変更の子 | 先にリファクタリングを置くと |
| --- | --- |
| k ≥ 2 | 費用が真に下がる（`Task.Plan.splitCost_refactorFirst_lt`） |
| k = 1 | 費用は変わらない（`Task.Plan.splitCost_refactorFirst_single`）。その子の PR で整えればよい |

これが、[プロジェクトマネージャー](../ProjectManager/project-manager.md)の見張る、先にリファクタリングを置く決まり（`Issue.RefactoringFirst`）と、置かない理由の、費用の裏づけになる。

ただし、先にリファクタリングを置くと、待たせた子がどれもリファクタリングの上に積まれるので、中の巻き込みは少なくとも待たせた子の数だけ増える（`Task.Plan.innerReach_refactorFirst`）。外の巻き込みは変わらない（`Task.Plan.outerReach_refactorFirst`）。そのため、人が払う費用が下がっても、辞書式には悪くなり、割り直しではない（`Task.Plan.not_resplit_refactorFirst`）。先にリファクタリングを置く決まりは逸脱の段の規則（置かない理由で例外を認める）なので、中の巻き込みが増えることは、置かない理由になりうる。

先頭に足すリファクタリングは、衝突の費用を変えない場合に限って比べる（`Task.Plan.conflictCount_refactorFirst`）。作業領域 z に触れる子は k 個の子のすべてで、ほかの子の作業領域は z と重ならず、足すリファクタリングは今の子でなく、どの子もそれより先に来ない。ほかの子が z と重なれば、先頭のリファクタリングとその子が並行に重なり、衝突が本当に増える。

### 割り直し

リファクタリングは、振る舞いを変えずに、読む費用を下げる。割り直し（`Task.Plan.Resplit`）は、その Issue の木の版である。済んでいない親 Issue の子を書き換え、次の三つを保つ。

| 保つもの | 中身 |
| --- | --- |
| 親の要件 | 根の作業（`task`）を変えない。書き換えるのは、子の分け方と、子が待つリファクタリングだけ（`Task.Plan.Resplit.requirements_eq`） |
| 健全さ | 割り直したあとも健全である（`Task.Plan.Resplit.healthyAt`） |
| 済んだ子 | すでに取り込まれた子は取り消せないので、新しい子に残る（`Task.Plan.Resplit.done_mem`） |

そのうえで、割り方を辞書式に悪くしない。割り直しは、外の巻き込みを増やさず（`Task.Plan.Resplit.outerReach_le`）、外の巻き込みが同じなら中の巻き込みを増やさず（`Task.Plan.Resplit.innerReach_le`）、取り返しのつかなさが同じときにだけ、人が払う費用を下げる（`Task.Plan.Resplit.splitCost_le`）。比べる相手（同じ親の健全な割り方）は親の作業だけで決まるので、段ごとの最小は割り直しで変わらず、段ごとの超過は増えない（`Task.Plan.Resplit.splitEntropy_le`）。リポジトリでは、[Requestor](../Requestor/requestor.md) が分解の手当てを済んでいない親に当てて割り直す。新しい子に残らなかった元の子とその子孫は、ほかの開いた親の子でなければ、その手当ての中で閉じる。

先頭にリファクタリングを足すこと（`Task.Plan.refactorFirst`）は、健全な割り方を健全に保つ（`Task.Plan.refactorFirst_healthyAt`）が、中の巻き込みを増やすので、割り直しではない（`Task.Plan.not_resplit_refactorFirst`）。健全さには、足すリファクタリングが今は Blocked でないこと、つまり先頭のリファクタリングの前提が閉じていることを前提に置く。先頭のリファクタリングが進められなければ、それを待つ子も進められず、書き換えた計画が止まるため。待たせる子は、済んでいない変更の子に限る。済んだ子を待たせると、済んだ子を書き換えることになるため。

辞書式に最小の割り直しを選べば、それより辞書式に良い割り直しはない（`Task.Plan.exists_resplit_best`）。そのため、費用が真に小さい割り直しもない（`Task.Plan.exists_resplit_least`）。

### 見込みと実績

割り方の費用は、子の PR が出る前に見込む。比べたい別の割り方には PR がないので、実際の逸脱では比べられないため。見込めない逸脱（写し）は数えない。子の PR の実際の逸脱は、見込みが外れたことを教えるもので、割り直しの合図になる。

子の PR が見込みを外れたか（`PullRequest.Unforeseen`）は、費用の和ではなく、逸脱の種類ごとに比べる。種類ごとに費用の単位が違うためである。人が確かめる費用は、見込みも実績も PR の CI の証拠で測るので、差が出るのは加えた振る舞いが見込みと違うとき、つまり範囲を変えたときに限られる（`PullRequest.checkedCost_of_not_rescoped`）。見込みが外れたら、[プロジェクトマネージャー](../ProjectManager/project-manager.md)が、その親 Issue の割り直しを Requestor に求める（`ProjectManager.Norm.reconsidered`）。

### 割り方のまだ決めていないこと

- 中の巻き込みを、子を待つ子の数で数えると、土台の子と上の子を一つにまとめる割り方は、待つ子が減るので、中の巻き込みが小さく見える。土台を確かめずに上を積むことを止めるのは、ここでは扱わず、人が実動作で確かめる側に任せる。
- 先にリファクタリングを置く決まり（`Issue.RefactoringFirst`）と、中の巻き込みを増やさないことの、どちらを優先するか。今は、中の巻き込みが増えることは、置かない理由になりうるとだけ言う。
- 割り方の中の巻き込みを、子ごとの和で持つか、最大で持つか。今は和で持つ。
- 外の巻き込みは、子ごとに割る時点の同じ断面から見込む（人が確かめる費用と同じ）。前の子が済んだあとの断面で見込むかは、人が確かめる費用と合わせて決める。
- 見込みと実績で、外の巻き込みを比べるか。今は、取り返しのつかなさを、割る時点の見込みでだけ比べる。

- 「同じ親」は、計画の根の作業（`task`）が同じことと読む。待つリファクタリングと子の分け方は、割り方の一部なので違ってよい。Issue の文書の違い（題や前提の書き方）は比べない。
- 先にリファクタリングを置く費用は、k 個の子がリファクタリングと同じ作業領域に触れる場合に限って示した。作業領域が部分的に重なる場合は扱わない。
- 衝突を解く費用を、理由を書いて読む費用（`Developer.justify`）と分けるか。今は、衝突をどう解いたかを書いて読むことを、理由一つを書いて読むことと同じ形と見て、同じ単位で数える。
- 前提に要件を足して待たせる形（`Task.Plan.splitCost_replace_after_lt`）は、待たせる子がリファクタリングでない場合に限って示した。リファクタリングは、ほかの子の待つリファクタリングとして指されうるので、置き換えるとその順番が切れる。
- 割り直しで閉じた Issue に応える PR も、解決済みのままリポジトリに残る親 Issue の子なら、その親について、親のブランチへ入れない逸脱を運ぶ。解決済みの親は開いた Issue ではないので、閉じるかを決めるときには数えない。閉じた Issue の PR とブランチの片づけと合わせて扱う。
