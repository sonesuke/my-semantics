---
type: concept
title: リポジトリ
description: ブランチの集まり。main も幹というブランチで、どのブランチも役割・分かれ元・出来事の履歴を持ち、Issue に依存しない。ブランチへ入れるのも閉じるのも、PR の承認による。今の成果物も、Issue と PR の状態も、履歴と承認から求める。
tags: [development, repository, branch]
sources:
  - resource: ./Branch.lean
  - resource: ./Model.lean
  - resource: ../Deviation/Model.lean
  - resource: ../PullRequest/Parent.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-06T00:00:00Z" }
---

# リポジトリ

リポジトリ（`Repository`）は、幹（main）と、幹でないブランチを持つ。作られたすべての Issue と PR、PR の承認の記録、親 Issue と親のブランチの対応も持つ。

今の成果物も、Issue と PR の状態も、フィールドとしては持たず、main の履歴と承認の記録から求める。状態を別に持つと、履歴と食い違い得るためである。

| 求めるもの | 求め方 |
| --- | --- |
| 今の成果物（`Repository.artifact`） | main の今の成果物 |
| 一貫している（`Repository.Consistent`） | main の履歴が一貫している |
| Issue が解決された（`Repository.Resolved`） | その Issue に応えて範囲を届けたいつもの PR のマージが、main の履歴にある。親 Issue なら、それに答える親の PR が main に入った（`Repository.resolved_of_parent`）。親のブランチを持たない親 Issue なら、子がすべて解決された（`Repository.resolved_of_unpaired`） |

マージの条件に正しさは求めない。逸脱があれば PR が理由を示し、受け入れるかは承認で判断する。

- 親のブランチを持たない親 Issue（下の「親のブランチ」）は、親の PR がないので、子がすべて解決されれば解決とする。そのとき、親の PR の振り返りは抜ける。

## ブランチ

ブランチ（`Branch`）は、名前・役割・分かれ元・分かれた時点の成果物・出来事の履歴を持つ。Issue には依存しない。ブランチは、Issue のためだけでなく、develop のように Issue と関係なく生きることもあるためである。どの Issue のためのブランチかは、ブランチではなく、その Issue に応える PR が持つ（[PR](../PullRequest/pull-request.md)）。

### 役割

役割（`Branch.Role`）は、次の四つ。途中では変わらない。変えたいときは、ブランチを切り直す。

| 役割 | 意味 |
| --- | --- |
| 幹（`trunk`） | main。分かれ元を持たない |
| 長命の統合（`longIntegration`） | develop のように、子の PR を受け続け、閉じなくてよい |
| 短命の統合（`shortIntegration`） | 子の PR を集め、上へ取り込んで閉じる |
| 作業（`work`） | ファイルの変更を積み、PR で上へ取り込んで閉じる |

- 短命の統合ブランチは、親 Issue の親のブランチとして使う（下の「親のブランチ」）。長く生きるほど、分かれ元との差を取り込み直す（アップデートする）手間がかかる。
- 短命の統合ブランチを持つと、上へ取り込む PR の承認で必ず振り返ることになる。子をすべて直接 main に入れると、振り返りは、誰かが思い出さないと起きない。

### 分かれ元

分かれ元（`Branch.Origin`）は、どのブランチの、どの時点（分かれ元の履歴の、先頭からの出来事の数）から分かれたか。幹だけは持たない（`Branch.Rooted`）。分かれた時点の成果物は、分かれ元のその時点の成果物（`Branch.artifactAt`）である（`Repository.Forked`）。幹では、分かれた時点の成果物が、最初の成果物になる。

### 出来事の履歴

履歴は、出来事（`Branch.Event`）を古い順に並べたもの。

| 出来事 | 意味 | 成果物 |
| --- | --- | --- |
| 子の PR のマージ（`merge`） | 子の PR を、このブランチに入れる | 入れた中身の結果になる |
| アップデート（`update`） | 取り込み元（ふつうは分かれ元）の、ある時点までを取り込む。PR を伴わない | 衝突の解消を含めた結果になる |
| 上への取り込み（`integrate`） | PR で、分かれ元へ入れた | 変わらない |
| 閉じる（`close`） | ブランチを閉じる | 変わらない |

子の PR が入れる中身（`Branch.Incoming`）は、いつもの PR なら承認されたファイルの変更、親の PR なら子のブランチの今の成果物である。どちらも承認された PR を持つので、入れた先のブランチの履歴から、応えた Issue（`Branch.Incoming.issue`）が分かる。

今の成果物も、閉じたかどうかも、状態としては持たず、履歴から求める。

| 求めるもの | 求め方 |
| --- | --- |
| 今の成果物（`Branch.artifact`） | 分かれた時点の成果物に、出来事を順に当てる |
| ある時点の成果物（`Branch.artifactAt`） | 先頭からその数の出来事を当てる |
| いつもの PR のマージの履歴（`Branch.merged`） | 履歴のうち、いつもの PR のマージ |
| 入れた中身の履歴（`Branch.incomings`） | 履歴のうち、子の PR のマージで入れた中身（いつもの PR も親の PR も） |
| 閉じた（`Branch.Closed`） | 履歴に、閉じる出来事がある |
| 一貫している（`Branch.Consistent`） | どの子の PR も、その時点の成果物に適用できる |

- 子の Issue が済んだか・Blocked かは、どのブランチの成果物に対してかで決まる。
- アップデートで衝突を解くと、その解消（`Branch.resolutions`）は、取り込んだブランチの変更になる。解消は、先に入った PR の要件を外さず、成果物を正しく保たなければならない（`Branch.ResolutionsSound`）。そのブランチを上へ入れる PR が承認する（[PR](../PullRequest/pull-request.md)）。

### 決まり

ブランチは、次の決まりに従う（`Branch.WellFormed`）。リポジトリは、幹が main 一つで、どのブランチも決まりに従い、分かれ元から分かれていることを求める（`Repository.WellFormed`）。PR の側の決まり（`Repository.Based`・`Repository.Sourced`）と、親 Issue と親のブランチの対応（`Repository.Paired`）も、ここに含める。これらの決まりと一貫していること（`Branch.Consistent`・`Repository.Consistent`）は条件の段（`Accepts`、[規則の強さ](../../Discipline/discipline.md)）にあり、理由を書いても外れられない。決まりから外れることに理由があるものは、下の「ブランチの逸脱」として逸脱の段に置く。

| 決まり | 中身 |
| --- | --- |
| 分かれ元（`Branch.Rooted`） | 分かれ元を持たないのは、幹だけ |
| 閉じた後（`Branch.ClosedLast`） | 閉じる出来事があれば、それが最後の出来事。閉じた後は、何も積まない |
| ブランチ保護（`Branch.Protected`） | 幹は、PR のマージ以外では変更を入れない |

- 閉じたブランチに出来事を積むと、決まりに従わない（`Branch.not_closedLast_record_of_closed`）。
- いつもの PR は、入れ先のその時点の成果物から作られている（`Repository.Based`）。
- 親の PR は、出し元のブランチを名前で指し、名前で引いたブランチに合っている（`Repository.Sourced`、[PR](../PullRequest/pull-request.md)）。

### 親のブランチ

親 Issue は、必ず親のブランチ（短命の統合ブランチ）を一つ持ち、子の PR をそこに集め、親の PR で上へ入れる。

- 対応（`Repository.ParentBranch`）は、ブランチではなく、リポジトリが親の PR より前から持つ（`parentBranches`）。ブランチは Issue に依存しないので、ブランチの側には持たせられない。親の PR は最後に作るので、それより前の子の PR の入れ先を決められない。
- 親 Issue 一つにブランチは一つ、ブランチ一つに親 Issue は一つ。対応する Issue は子を持ち、ブランチは短命の統合ブランチである（`Repository.Paired`）。
- 親の PR は、応える親 Issue に対応するブランチを出し元とする（`Repository.WellFormed`）。
- 子の Issue に応える PR は、親のブランチへ入れる。入れないのは、ブランチの逸脱（`offParent`）である。親のブランチを持たない親 Issue の子の PR も、これに当たる（`Repository.carries_offParent_of_unpaired`）。親のブランチへ入れれば、この逸脱は運ばない（`Repository.not_carries_offParent`）。

## ブランチの逸脱

ブランチの逸脱（`PullRequest.BranchDeviation`）は、ブランチの決まりから外れる行為である。逸脱は、理由（Justification）が必要な行為でしかない。release や hotfix のように、外れることに理由がある場合のためにある。

| 逸脱 | 例 | 運ぶ PR（`Repository.Carries`） |
| --- | --- | --- |
| 分かれ元以外へ入れる（`offOrigin`） | develop から切った release を main へ入れる。main から切った hotfix を develop へも入れる | 入れ先が、出し元の分かれ元でない PR |
| 分かれ元以外から取り込む（`foreignUpdate`） | 兄弟のブランチの変更を、アップデートで取り込む | そのブランチを上へ入れる PR |
| 閉じない役割のブランチを閉じる（`closesLongLived`） | 使わなくなった develop を閉じる | 長命のブランチを閉じる破棄の PR |
| 作業ブランチが子の PR を受ける（`intoWork`） | 作業ブランチに、さらに子の PR を入れる | 入れ先が作業ブランチの PR |
| 親のブランチへ入れない（`offParent`） | 親のブランチを持たず、子の PR を main へ直接入れる | 子の Issue に応え、入れ先が、その親 Issue の親のブランチでない PR |

- どれも、PR が運ばないか、それを運ぶ PR の逸脱として理由を持つ（`Repository.Justified`。逸脱＋理由の段、`Admits`、[規則の強さ](../../Discipline/discipline.md)）。開いている PR は、どれも理由を持たなければならない（`Repository.BranchJustified`）。承認者が、承認する前に理由を読めるようにするためである。
- 分かれ元以外から取り込むのは PR を伴わないアップデートなので、そのブランチを上へ入れる PR が負う。
- いつもの PR がブランチの逸脱を運び、理由を持てば、PR の逸脱は空でない（`Repository.Justified.deviations_ne_nil`）。そのため、PR の文書には逸脱の理由の節がある（[PR](../PullRequest/pull-request.md)）。

## PR の承認と実行

ブランチへ入れるのも、ブランチを閉じるのも、PR の承認による（[PR](../PullRequest/pull-request.md)）。PR は、出し元のブランチを入れ先へ取り込むか、破棄するかを提案し、承認されたら、提案どおりに実行する（`Repository.execute`）。入れ先に入れる中身（`Repository.incoming?`）は、親の PR なら、出し元を名前で引いて、その今の成果物を添える。

| 提案 | 入れ先 | 出し元 |
| --- | --- | --- |
| 取り込み | 中身をマージする | 上への取り込みを積む。短命のブランチなら閉じる |
| 破棄 | 変わらない | 閉じる |

- 短命のブランチ（短命の統合・作業）は、上へ取り込まれたら閉じる。長命のブランチは閉じない（`Branch.closed_integrated_iff`）。
- 分かれ元へ入れるときは PR を伴う。アップデートは、PR を伴わない。

PR の一生は、提案と承認から求める。

| 一生 | 求め方 |
| --- | --- |
| 開いている（`Repository.OpenPullRequest`） | 作られ、まだ承認されていない |
| 取り込まれた（`Repository.Integrated`） | 取り込みを提案し、承認された |
| 破棄された（`Repository.Discarded`） | 破棄を提案し、承認された |

- 承認された PR は、取り込まれたか、破棄されたかのどちらか（`Repository.integrated_or_discarded`）。
- 実行すれば、その PR は承認されていて、もう開いていない（`Repository.approved_execute`）。
- いつもの PR がマージされた（`Repository.Merged`）とは、取り込まれたことである。

見積もりを超えない PR だけを積み重ねれば、main のどの時点でもリポジトリの費用は、直前の PR の既定路線を超えない（`Repository.cost_le_default`、[既定路線と逸脱](../Deviation/deviation.md)）。
