---
type: concept
title: PR
description: Issue に応えて、作った時点の成果物に対するファイルの変更と範囲を持ち、入れ先のブランチへの取り込みか破棄を提案して、承認を求めるもの。足りない部分を書かない PR は作れない。
tags: [development, pull-request]
sources:
  - resource: ./Model.lean
  - resource: ./Approver.lean
  - resource: ./Genre.lean
  - resource: ./Writer.lean
  - resource: ../Deviation/Model.lean
  - resource: ./Parent.lean
  - resource: ./Discard.lean
  - resource: ../Repository/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-06T00:00:00Z" }
---

# PR

PR（`PullRequest`）は、Issue に応えて、作った時点の成果物（`base`）に対するファイルの変更と、範囲を持つ。CI の結果と本文、本文の要約（タイトル）も持つ。

## 入れ先と提案

PR は、出し元のブランチ（`source`）と入れ先のブランチ（`target`）を持つ（[リポジトリ](../Repository/repository.md)）。作った時点の成果物は、入れ先のその時点（`point`）の成果物である（`Repository.Based`）。本文が作った時点の成果物に依存する型なので、成果物はフィールドとして持ち、入れ先との一致を決まりとして求める。

PR は、出し元を入れ先へ取り込むか、破棄するかを提案する（`PullRequest.Proposal`）。承認されたら、提案どおりに実行する（`Repository.execute`）。短命のブランチは、それで閉じる。PR が開いているか・取り込まれたか・破棄されたかは、提案と承認から求める。

## 範囲

範囲（`PullRequest.Scope`）は、引き受けた変更要件を持ち、それが Issue のとおりか、変えた理由を持つ（逸脱＋理由の段、`Admits`、[規則の強さ](../../Discipline/discipline.md)）。範囲を変えたのに理由を書かない PR は作れない。範囲を変えた（`PullRequest.Rescoped`）とは、引き受けた変更要件が Issue の変更要件と違うことである。

範囲の表の行は、Issue の要件一つ（葉の命題。`Issue.atoms`）ずつである（[Issue](../Issue/issue.md)）。範囲の要件一つずつ（`PullRequest.scopeAtoms`：引き受けた変更要件の提案する要件の葉）と比べる。

| 並び | 中身 |
| --- | --- |
| 引き受けた（`PullRequest.coveredAtoms`） | Issue の要件のうち、範囲にもある |
| 引き受けなかった（`PullRequest.uncoveredAtoms`） | Issue の要件のうち、範囲にない |
| 足した（`PullRequest.addedAtoms`） | 範囲の要件のうち、Issue にない |

- Issue の要件は、どれも、引き受けたか、引き受けなかったかのどちらか（`PullRequest.mem_covered_or_uncovered`）。
- 範囲を変えていなければ、引き受けなかった要件も、足した要件もない（`PullRequest.uncovered_added_nil`）。

## 本文

本文（`PullRequest.Body`）は、範囲・検証・見積もり・実装の理由・ブランチの逸脱・写しの逸脱・区域の外に触れた理由を持つ。本文は Issue・作った時点の成果物・変更後のファイル・CI 結果に依存する型なので、その変更の検証しか持てない（[検証](../Verification/verification.md)）。見積もりは既定路線（[既定路線と逸脱](../Deviation/deviation.md)）の費用で、既定路線の実装はないので提案者が見積もる。

## 届けることと解決すること

- 届ける（`PullRequest.Delivers`）：変更後の成果物が正しく、ルールに適合する。
- 解決する（`PullRequest.Resolves`）：Issue の変更要件どおりに実現し、正しく、ルールに適合する。

範囲を変えていなければ、この二つは一致する（`PullRequest.delivers_iff_resolves`）。

- 届けるなら、引き受けた変更要件の提案する要件は、変更後の成果物で成り立つ（`PullRequest.Delivers.proposed_holds`）。
- 解決するなら、Issue が提案する要件は、変更後の成果物で成り立つ（`PullRequest.Resolves.requirements_hold`）。

## 既定路線と逸脱（Model.lean）

PR は、変更の一つである（[既定路線と逸脱](../Deviation/deviation.md)）。PR を変更として見たもの（`PullRequest.change`）は、作った時点と変更後の成果物、既定路線で当てる Issue の変更要件と Issue の区域（`Issue.zone`）、見積もりと実装の理由を持つ。PR の既定路線（`PullRequest.DefaultMinimalSource`）・見積もりが正確（`PullRequest.EstimateAccurate`）・見積もりを超える（`PullRequest.OverEstimate`）は、それぞれ変更の上で定めたものを当てたものである。既定路線で当てるのは Issue の変更要件で、PR が引き受けた変更要件ではない。PR が整えるのは変更の周り（区域の中）までで、区域の外の汚れに触れない PR は、見積もりが正確なら見積もりを超えない。

PR の逸脱（`PullRequest.deviations`）は六つある。逸脱の個々の種類と、それを集めることは、PR が何をしたかという PR の性質なので、PR の側に置く。

| 逸脱 | 読む理由 |
| --- | --- |
| 範囲を変えた（上の「範囲」） | 範囲を変えた理由 |
| 確かめない部分がある（[検証](../Verification/verification.md)） | 確かめない理由 |
| 見積もりを超えた（`PullRequest.OverEstimate`） | 実装の理由 |
| ブランチの決まりから外れた（`PullRequest.BranchDeviation`、[リポジトリ](../Repository/repository.md)） | ブランチの逸脱の理由 |
| 理由つきの写しを入れた（`PullRequest.CopyDeviation`、[成果物](../Artifact/artifact.md)） | 写しを入れた、その時点の理由 |
| 区域の外に触れた（`PullRequest.OutOfZone`、[Issue](../Issue/issue.md)） | 区域の外に触れた理由 |

- 本文は見積もりを超えてよい理由をいつも持つので、どの PR も見積もりとの比較の規則を通り、理由を読むかは見積もりを超えたかで決まる（`PullRequest.admits_estimate`）。
- 逸脱があれば、承認者が逸脱の理由の節を読む費用が、承認の費用に加わる（下の「承認の費用と ROI」）。
- 見積もりが正確で見積もりを超えない PR は、既定路線より費用が大きくならない（`PullRequest.cost_le_default`）。そうした PR だけを積み重ねれば、どの時点でもリポジトリの費用は直前の PR の既定路線を超えない（`Repository.cost_le_default`、[リポジトリ](../Repository/repository.md)）。

## 承認

承認（`PullRequest.Approval`）は、人間が PR を受け入れる判断で、受け入れるかどうかの二値である。正しさ、理由と見積もりの妥当さ、要求の価値はここで判断する。範囲を変えた PR の承認は、その範囲の変更を認めることでもある。承認された PR だけがリポジトリの履歴に入る（[リポジトリ](../Repository/repository.md)）。

## 文書

PR は、承認者が読む文書として書く。[情報伝達](../../Documentation/documentation.md)の考え方を PR に当てはめ、承認者（読者）・文書の種類・書き手に分けて定める。

### 承認者（Approver.lean）

PR の文書の読者は、承認者という[役割](../../Documentation/Role/role.md)（`PullRequest.approver`）である。承認者は、これからソースを読む[開発者](../Developer/developer.md)たちのゲートキーパーで、この変更を入れても開発者たちの読む費用が不当に増えないかを、開発者たちに代わって判断する。承認者自身も開発者の一人で、作った時点の成果物のルールを知った上で PR の文書を読む（`PullRequest.ReadsAsApprover`）。承認者の目的（`PullRequest.Approver.purpose`）は、承認するかを判断すること。そのために、次の問い（`PullRequest.Approver.Question`）に答えが要る。

| 承認者の問い | 答える働き |
| --- | --- |
| このPRは何をするのか | 要約 |
| 承認するか | 判断してほしいこと |
| Issueは何を求めているのか | 範囲 |
| そのうち、このPRが引き受けたのは何か | 範囲 |
| 引き受けなかったのは何か | 範囲 |
| Issueにないのに、このPRが足したのは何か | 範囲 |
| 実装をどう変えたか | 変更 |
| 費用はどれくらいと見積もったか | 変更 |
| 動作を保証するために、何を確かめないといけないのか | 検証 |
| 実際に確かめたのは何か | 検証 |
| 何を確かめなかったのか | 検証 |
| なぜ範囲を変えてよいのか | 逸脱の理由 |
| なぜ確かめなくてよいのか | 逸脱の理由 |
| なぜ見積もりを超えてよいのか | 逸脱の理由 |
| なぜブランチの決まりから外れてよいのか | 逸脱の理由 |
| なぜ写しを置いてよいのか | 逸脱の理由 |
| なぜ区域の外に触れてよいのか | 逸脱の理由 |

- 問いは、PR のフィールド（`title`・`scope`・`estimate`・`verification` など）から立てる。
- 承認者が読まなければならない部分（`PullRequest.Approver.parts`）は、問いと一対一に対応する。ただし理由の問いは、外れ方の理由一つごとに部分がある。
- 範囲の部分（Issue が求めるもの・引き受けた・引き受けなかった・足した）は、それぞれ要件一つずつの並びを持つ（上の「範囲」）。並びが空でも、部分はある。
- 理由の問いは、外れ方がある PR でだけ加わる。そのため、承認者の役割は PR ごとに決まる。
- 引き受けなかったもの・足したもの・確かめなかったものがなくても、ないことを伝える。
- 見積もりは、開発者たちがこれから読むルールとソースの費用の、既定路線での見積もりである。実装の理由が要るかどうかの基準でもある。基準を大きく書けば理由を書かずに済むので、水増しを確かめられるよう、超えたかどうかにかかわらずいつも問う。

#### 承認の費用と ROI

承認の費用（`PullRequest.approvalCost`）は、承認者が PR の文書を読む費用（[読者](../../Documentation/Reader/reader.md)の `Reader.totalCost`）。ブロックの木の費用は節を読む費用の和なので、逸脱（[既定路線と逸脱](../Deviation/deviation.md)）があれば、逸脱の理由の節を読む費用が加わる（`PullRequest.Describes.approvalCost_of_deviation`）。

ROI（`PullRequest.roi`）は、承認者が一度払う費用（承認の費用）に対して、開発者たちが読むたびに減る費用を比べる。PR の価値 1 と、見積もりより減った費用を読まれる回数分だけ足したものを、承認の費用で割ったもの。価値を 1 に固定するのは、動かせると差の項を好きなだけ希薄にできるためである。見積もりを超えず、節が一つでもある PR の文書なら、ROI は正になる（`PullRequest.roi_pos`）。

### 文書の種類（Genre.lean）

PR の文書の種類（`PullRequest.genre`）は、[文書の種類](../../Documentation/Document/Genre/genre.md)の考え方を PR に当てはめたもの。働きを次の順に並べる。

| 働き | 何をするか | 形 |
| --- | --- | --- |
| 要約 | この PR が何をするかを示す | 一文で言い切る |
| 判断してほしいこと | 何に答えればよいかを示す | はい／いいえで答えられる一文の依頼 |
| 範囲 | 承認したら何を受け入れるかの境界を示す | 表 |
| 変更 | ファイルの変更の要点を示す | 表 |
| 検証 | 正しいと信じてよい根拠を示す | 表 |
| 逸脱の理由 | 既定路線から外れてよい理由を示す | 箇条書き |

- 判断してほしいことを要約の直後に置くのは、承認者が何を判断するために読むのかを先に知らせるため。
- 逸脱の理由は、逸脱があるときだけ最後に置く（省いてよい働き）。
- 表のセルは短く書き、補足は表の外に出す。範囲の表は、要件ごとに出どころと引き受けたかを列にする。検証では CI の結果を書き写さない。
- PR や Issue を番号（`#123`）で参照する節（`PullRequest.ReferencesByNumber`）は、番号の中身が見えるように書く（`PullRequest.NumbersShown`）。番号はリンクになるので、やめずに使う。GitHub の表示は、書く場所で次のように違う。

  | 書き方 | 箇条書きの中 | 地の文・表の中 |
  | --- | --- | --- |
  | `#123` | 題に展開される（文の途中でも） | 番号のリンクのまま |
  | `[#123](URL)`（明示のリンク） | 番号のリンクのまま | 番号のリンクのまま |

  - 箇条書きでは、展開を使い分ける（`PullRequest.ChoosesExpansion`）。題を見せたい番号だけを `#123` と書き、文の途中で触れる番号は明示のリンクにする。文の途中で題が展開されると、文が読めなくなるため。
  - 展開されない番号（表・地の文・明示のリンク）には、言葉で中身を添える（`PullRequest.AnnotatesNumbers`）。
  - この決まりは、[Issue](../Issue/issue.md) の文書も使う。Issue の文書が PR の文書の種類と承認者を引き込まずに使えるよう、問い「Issueは何を求めているのか」（`PullRequest.Approver.Question.requested`）と一緒に、表（`Model.lean`）に置く。
- 節をまたいでは、Issue と同じ語を使い、言い直さない。

### 書き手（Writer.lean）

書き手（`PullRequest.writer`）は、承認者が読まなければならない部分を、内容として述べる。内容が PR を表す（`PullRequest.Describes`）とは、次のこと。

- 伝えるべき部分のそれぞれについて、それを述べる事柄（`PullRequest.States`）が内容にあり、その事柄の話題は部分の話題である。
- 内容には、どの部分も述べない事柄がない。

#### 書き手が PR を表すと言えること

| 定理 | 言えること |
| --- | --- |
| `Describes.deviation_mem` | 逸脱があれば、逸脱の理由の節がある |
| `Describes.fulfilled` | 内容を理解したモデルは、承認者の目的を果たせる |
| `Describes.fulfills` | 承認者が読んで理解できれば、受け入れの条件を満たす |
| `Describes.approvalCost_of_deviation` | 逸脱があれば、逸脱の理由の節を読む費用が承認の費用に加わる |

- `deviation_mem`：書き手が意味を保ち、種類に従って節にした文書についての定理。種類では省いてよい逸脱の理由の節が、PR を表すことで必須になる。
- `fulfilled`：内容は部分ごとにその話題に答える事柄を持つので、理解すれば、承認者の必要とする話題を網羅する。
- `fulfills`：受け入れの条件の「目的を果たせる」（`Reader.Fulfills`）が成り立つ。書き手の側の性質（内容が PR を表す）と、読者の側の性質（目的を果たせる）が、こうしてつながる。

## 親の PR（Model.lean・Parent.lean）

PR は、選言として表す（`AnyPullRequest`）。leaf の Issue に応えるいつもの PR（`PullRequest`）か、親の Issue に応える親の PR（`ParentPullRequest`）か、ブランチを閉じる破棄の PR（`DiscardPullRequest`、下の「破棄の PR」）のどれか。いつもの PR と親の PR は取り込みを、破棄の PR は破棄を提案する（`AnyPullRequest.proposal`）。承認（`AnyPullRequest.Approval`）・承認者・文書の種類も、どの PR かで場合分けする。

PR そのもの（いつもの PR・親の PR・破棄の PR と、その選言）は `Model.lean` に置き、親の PR と破棄の PR の承認者と文書の種類は、それぞれ `Parent.lean`・`Discard.lean` に置く。ブランチ（[リポジトリ](../Repository/repository.md)）は PR そのものだけを使うので、文書の側を使わずに済む。

親の PR は、子の PR を集めたブランチ（[リポジトリ](../Repository/repository.md)）を、入れ先（分かれ元）に入れる。応える Issue は、ブランチではなく親の PR が持つ。ブランチは Issue に依存しないため。

| | いつもの PR | 親の PR |
| --- | --- | --- |
| 応える Issue | leaf の Issue | 子を持つ Issue |
| 正しさの根拠 | 検証（確かめたか・確かめない理由） | 子と承認された PR の表と、衝突の解消 |
| 文書の働き | 要約・判断してほしいこと・範囲・変更・検証・逸脱の理由 | 要約・判断してほしいこと・範囲・衝突の解消・振り返り・逸脱の理由 |
| 承認者が判断すること | 正しさ、理由と見積もりの妥当さ、要求の価値 | 子が親を覆うか、衝突の解消の妥当さ、取りこぼしの行き先 |

親の PR が持つもの：

| 持つもの | 意味 |
| --- | --- |
| 応える Issue（`issue`） | 親 Issue |
| 出し元（`source`） | 子の PR を集めたブランチの名前。応える親 Issue に対応する親のブランチ（[リポジトリ](../Repository/repository.md)） |
| 入れ先（`target`） | 入れ先のブランチ |
| 子が親を覆う（`covered`） | 親の要件一つずつが、どれかの子の要件一つ |
| 取りこぼしの行き先（`leftovers`） | 振り返りで見つかった取りこぼしを引き受ける Issue |
| ブランチの逸脱（`branchDeviations`） | ブランチの逸脱と、その理由 |

### 出し元を名前で指す

親の PR は、出し元のブランチを名前で指し、ブランチの値は持たない。ブランチの今の成果物は、リポジトリから引いて求める。入れ先に入れる中身（`Branch.Incoming`）は、承認された親の PR を持ち、入れた先のブランチの履歴から、応えた親 Issue が分かる。ブランチの履歴が親の PR を持つので、親の PR がブランチの値を持つと、循環するためである。

名前で引いたブランチについて、次が成り立つことを、決まりとして求める（`ParentPullRequest.Fits`、`Repository.Sourced`）。いつもの PR の作った時点の成果物が、入れ先との一致を決まり（`Repository.Based`）として求めるのと並ぶ。

| 決まり | 意味 |
| --- | --- |
| 子と承認された PR の表（`answers`） | どの子にも、ブランチに入って、それに答えた PR がある（`Branch.Incoming.Answers`）。いつもの PR なら解決し、入れ子の親の PR なら、その子の要件が入れた成果物で成り立つ |
| 入れた中身を外さない（`keeps`） | ブランチの後の PR が、先に入れた中身を外さない（`Branch.Incoming.Kept`）。いつもの PR の要件は取り込まれたまま、入れ子の親の PR の親 Issue の要件は成り立ったまま |
| 衝突の解消（`resolved`） | アップデートでの解消が、先に入った PR の要件を外さず、成果物を正しく保つ（`Branch.ResolutionsSound`） |
| 正しい（`correct`） | ブランチの成果物が正しい |

- 承認を実行するとき、入れ先には、名前で引いた出し元の今の成果物が入る（`Repository.incoming?`）。
- 出し元に合う親の PR は、入れ先に、応えた親 Issue に答える中身（親の要件が成り立つ成果物）を入れる（`Repository.Sourced.incoming`）。そのため、入れ先の親の PR の表は、それを入れ子の子への答えとして数えられる。

### 中身を承認するのは一度だけ

中身を承認するのは、それが生まれたブランチの PR で、一度だけ。上の PR は、それを外していないか（`keeps`）を見る。

- 子のファイルの変更・見積もり・検証は、子の PR で承認済みなので、親の PR は持たず、判断し直さない。
- アップデートで衝突を解くと、取り込んだブランチに、どの子の PR にもない中身（衝突の解消、`Branch.resolutions`）が入る。解消は、取り込んだブランチの変更で、git の性質どおり、そのブランチの PR が承認する。作業ブランチなら、その解消はいつもの PR のファイルの変更に含まれる。短命の統合ブランチなら、親の PR が承認する。
- そのため、親の PR は子の総体ではなく、「子と承認された PR の表 ＋ 子の要件を外さない解消」である。親の PR は、ファイルの変更として、衝突の解消だけを持ち得る。
- アップデートのないブランチには、解消がない（`Branch.resolutionsSound_of_no_update`）。

### 親の要件が満たされたことの証明

- 親の PR が出し元のブランチに合っていれば、いつもの PR が解決した子は、ブランチの成果物で済んでいる（`ParentPullRequest.done`）。入れ子の親の PR が応えた子も含めて、どの子の要件もブランチの成果物で成り立つ（`ParentPullRequest.children_hold`）。そのため、親の要件はブランチの成果物で成り立つ（`ParentPullRequest.requirements_hold`）。子が親 Issue でも、入れ子にできる。証明は、子が親を覆う・表・外さない・正しいに頼るので、解消があっても保たれる。

### 承認者と文書（Parent.lean）

- 承認者（`AnyPullRequest.approver`）も、どの PR かで場合分けする。親の PR の承認者（`ParentPullRequest.approver`）の問いは、要約・判断してほしいことに加えて、子に承認された PR があるか・子が親を覆うか・衝突の解消は子の要件を外さず成果物を正しく保つか・取りこぼしと行き先・振り返りの学び。子の中身の外れ方の理由の問いは持たない。ブランチの逸脱があるときだけ、その理由の問いが加わるので、承認者は親の PR ごとに決まる。
- 親の PR の文書に検証の節がないのは、省いたのではなく、根拠が範囲の表と衝突の解消に移ったためである。
- 文書の種類（`ParentPullRequest.genre`）の範囲は、子の Issue と承認された PR の表と、取りこぼしと行き先の表で示す。衝突の解消は、解いた衝突ごとに表で示し、アップデートがなければ省いてよい。振り返りは、学びを一つずつ箇条書きで示す。
- 番号で参照する節は、いつもの PR と同じく、番号の中身が見えるように書く（`PullRequest.NumbersShown`）。範囲の表と衝突の解消の表では、番号が展開されないので、Issue にも PR にも中身を添える。

## 破棄の PR（Model.lean・Discard.lean）

破棄の PR（`DiscardPullRequest`）は、出し元のブランチを、入れ先へ取り込まずに閉じる。閉じるときも PR を伴わせるのは、捨てる判断にも、理由と読む人を要るようにするためである。

| 持つもの | 意味 |
| --- | --- |
| 出し元（`source`） | 閉じるブランチ |
| 入れ先（`target`） | 出し元の分かれ元 |
| 破棄の理由（`reason`） | なぜ取り込まずに閉じてよいか |
| ブランチの逸脱（`branchDeviations`） | 閉じない役割のブランチを閉じるなど、ブランチの逸脱と、その理由 |

- 取り込まないので、ファイルの変更・検証・見積もりを持たない。Issue にも応えない（`AnyPullRequest.issue?`）。
- 承認者（`DiscardPullRequest.approver`）の問いは、要約・判断してほしいことと、なぜ破棄してよいのか。ブランチの逸脱があれば、その理由の問いが加わる。
- 文書の種類（`DiscardPullRequest.genre`）は、要約・判断してほしいこと・破棄の理由（箇条書き）の順に並べ、ブランチの逸脱があれば、逸脱の理由を最後に置く。

## ブランチの逸脱

どの PR も、自分が運ぶブランチの逸脱（`PullRequest.BranchDeviation`、[リポジトリ](../Repository/repository.md)）と、その理由を持つ（`AnyPullRequest.branchDeviations`）。いつもの PR では、本文（`PullRequest.Body.branchDeviations`）に持ち、逸脱（`PullRequest.deviations`）に加わる。承認者の問いに「なぜブランチの決まりから外れてよいのか」が加わり、逸脱の理由の節で答える。親の PR と破棄の PR の文書にも、ブランチの逸脱があるときだけ、逸脱の理由の節を最後に置く。

## 写しの逸脱

理由つきの写し（`Artifact.JustifiedCopy`、[成果物](../Artifact/artifact.md)）は逸脱であり、逸脱は承認で理由を読まれなければならない。

- PR の結果の断面に、作った時点の断面になかった理由つきの写しがあれば（`PullRequest.CopyDeviation.Introduced`）、それは PR の逸脱（`PullRequest.CopyDeviation`）である。
- 本文は、写しの逸脱と、その時点の理由を持つ（`PullRequest.Body.copyDeviations`）。入れた理由つきの写しは結果の断面から決まるので、どの写しの逸脱も、入れていないか、理由を持つ（`PullRequest.Body.copies`、`Admits`）。書かずに済ませられないようにする。
- 写しのそばの理由は「そうあり続ける理由」、PR の理由は「その時点の理由」で、二つは別の事実である。
- 写しの逸脱の理由は、逸脱（`PullRequest.deviations`）に加わる。承認者の問いに「なぜ写しを置いてよいのか」が加わり、逸脱の理由の節で答える。
- PR が理由つきの写しを入れれば、逸脱は空でない（`PullRequest.deviations_ne_nil_of_copy`）。そのため、PR の文書には逸脱の理由の節がある。

## 区域の逸脱

Issue は区域（`Issue.zone`、触れてよい場所、[Issue](../Issue/issue.md)）を持つ。PR が整えるのは区域の中までで、区域の外に触れることは逸脱である。

- PR が区域の外に触れた（`PullRequest.OutOfZone`）とは、結果の断面が、区域の外で作った時点の断面と一致しない（`Artifact.SameOutside` でない、[成果物](../Artifact/artifact.md)）ことである。
- 本文は、区域の外に触れないか、触れた理由を持つ（`PullRequest.Body.zone`・`zoneJustification`、`Admits`）。範囲を変えた理由（`PullRequest.Scope`）と同じ形である。触れたかは結果の断面から決まるので、書かずに済ませられない（`PullRequest.zoneJustification_of_outOfZone`）。
- 区域の外に触れた理由は、逸脱（`PullRequest.deviations`）に加わる。承認者の問いに「なぜ区域の外に触れてよいのか」が加わり、逸脱の理由の節で答える。
- PR が区域の外に触れれば、逸脱は空でない（`PullRequest.deviations_ne_nil_of_outOfZone`）。そのため、PR の文書には逸脱の理由の節がある。
