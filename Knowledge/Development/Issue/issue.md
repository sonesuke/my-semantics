---
type: concept
title: Issue
description: 変更を求めるもの。要求の Issue とリファクタリングの Issue の種類がある。なぜこの変更を求めるか（困りごと）から始まり、満たされたかを判断できる変更要件へと詰められていく。実装する人と PR の承認者が読み、PR は承認の時点の Issue に応える。
tags: [development, issue, requirement]
sources:
  - resource: ./Model.lean
  - resource: ./Reader.lean
  - resource: ./Genre.lean
  - resource: ./Writer.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-06T00:00:00Z" }
---

# Issue

Issue（`Issue`）は、変更を求めるもの。ファイルの変更は持たない。ファイルの変更は PR が持つ（[PR](../PullRequest/pull-request.md)）。Issue の書き手は [Requestor](../Requestor/requestor.md)、読者は実装する人（[開発者](../Developer/developer.md)）と PR の承認者である。

このページは、良い Issue の形を述べる。そのうち、要件の構造・詰め終わった Issue・親子と順番・良い親 Issue・本文の形はモデルにあり、それ以外（詰め方・コメント・束ね方・縦の分け方・外れる場合）は説明にとどめている。

## Lean で読むもの

- `Model.lean`（Issue そのもの）
  - Issue：`Issue.Kind`・`Issue`・`Issue.changeRequest`・`Issue.Refactoring`・`Issue.requirements`・`Issue.atoms`・`Issue.Refined`・`Issue.requirements_hold_of_atoms`
  - 親子：`Issue.Leaf`・`Issue.Covered`・`Issue.requirements_hold_of_children`
  - 順番と状態：`Issue.Precedes`・`Issue.DoneAt`・`Issue.BlockedAt`・`Issue.blockedAt_of_precedes`・`Issue.StartableAt`
  - 良い親 Issue：`Issue.ProgressingAt`・`Issue.Acyclic`・`Issue.PrerequisitesClosed`・`Issue.progressingAt_of_acyclic`・`Issue.HealthyAt`・`Issue.HealthyAt.exists_startable`
- `Reader.lean`（読者）：`Issue.leafReader`・`Issue.parentReader`・`Issue.reader` と、読者の問い（`Issue.Leaf.Reader.Question.*`・`Issue.Reader.Question.*`）
- `Genre.lean`（文書の種類）：`Issue.leafGenre`・`Issue.parentGenre`・`Issue.genre`・`Issue.document`・`Issue.StatesProgress`・`Issue.Diagrammed`・`Issue.parentDocument_no_progress`
- `Writer.lean`（書き手）：`Issue.Leaf.parts`・`Issue.Leaf.Describes`・`Issue.leafWriter`・`Issue.Leaf.Describes.fulfilled`・`Issue.Leaf.Describes.fulfills`

## 要求の Issue とリファクタリングの Issue

| | 要求の Issue（`Issue.Kind.request`） | リファクタリングの Issue（`Issue.Kind.refactoring`） |
| --- | --- | --- |
| 持つもの | 変更要件（なぜを含む）と区域 | なぜ（区域の読む費用が高いこと）と区域 |
| 縛り | 要件が成り立つ | 要件・振る舞い・ルールを変えない（`PullRequest.Keeps`、条件の段） |
| 終わったか | 要件が成り立つ（`PullRequest.Resolves`、条件） | 縛りを守り、区域のソースの費用が変更前より大きくない（`PullRequest.Refactors`、程度） |

- リファクタリングの Issue は、変更要件を持たない。費用を要件にすると程度に線を引くことになり、[規則の強さ](../../Discipline/discipline.md)と食い違うためである。振る舞いを変えたいなら、要求の Issue にする（[リファクタリング](../Refactoring/refactoring.md)）。
- Issue の理由は要求の価値を述べ、PR の既定路線を定める（[既定路線と逸脱](../Deviation/deviation.md)）。Issue の区域（`Issue.zone`、[成果物](../Artifact/artifact.md)）は、PR が整えてよい変更の周りを渡す。「範囲」は PR が引き受ける変更要件の意味で使うので、触れてよい場所は区域と呼ぶ。

## 本文の書き方

leaf の Issue の本文は、[情報伝達](../../Documentation/documentation.md)の考え方を当てはめた文書の種類（`Issue.leafGenre`）に従う。節は、なぜこの変更を求めるか・前提・変更要件・範囲の外の順に並べる。

- 要件は、一つずつ、満たされたかを判断できる形で、箇条書きで書く。要求が満たされたかは、振る舞いに置き換えずに、要求の言葉で書く。どの振る舞いで満たすかの案があれば、要件とは分けて、任意のものとして書く。
- 前提と範囲の外は、変更要件の節の中の段落でなく、節として持つ。前提は、実装する人が始められるかを先に知れるよう、変更要件より前に置く。
- 承認者の「Issueは何を求めているのか」は、PR の承認者の問いと同じ問い（`PullRequest.Approver.Question.requested`）を使う。答えの要件一つずつは、PR の範囲の表の行になる（[PR](../PullRequest/pull-request.md)）。
- Issue と PR で同じ語を使い、言い直さない。

## 詰め方

Issue は、一度書いたら終わりの文書ではない。本文は、なぜだけの状態から始まり、変更要件が書き足され、詰められていく。

| 段階 | 本文 | 例 |
| --- | --- | --- |
| 起票 | なぜだけ | 〇〇が使いづらい。なんとかしてほしい |
| 詰め終わり | なぜと、変更要件 | なぜ：〇〇が使いづらい。変更要件：〇〇の動きを××にする |

- 詰め終わっても、起票したときの困りごとは消えずに、なぜとして残る。
- 変更要件が、満たされたかを判断できる形になったら、PR を承認できる。モデルでは、どの葉の命題も形式的に検証できる Issue を、詰め終わった Issue（`Issue.Refined`）とする。
- PR は、承認の時点の Issue に応える。PR を進めながら、Issue の本文も一緒に詰めていってよい。
- 誰が本文を書き換えてよいか、書き換えをどう見張るかは、権限と統制の問題で、ここでは扱わない。

### コメント

GitHub の Issue には、コメント欄がある。詰めていくやり取り（問い、答え、案、決めたこと）は、コメントに残る。

| | 本文 | コメント |
| --- | --- | --- |
| 中身 | 今の時点の Issue | 詰めていくやり取り |
| 変わり方 | 書き換えられる | 積み重なる |
| 誰のため | 今読む人 | なぜそうなったかを辿りたい人 |

- 決まったことは、本文に書き戻す。コメントは、やり取りの記録で、結論の置き場所ではない。
- 本文だけで、読者の問いに答えられるようにする。コメントを全部読まないと、何が求められているかが分からない Issue は、結論が本文に戻っていない。

## 要件の構造

要件は、構造を持つ。上の要件を下に分けていくと、どこかで、満たされたかを判断できる要件に行き着く（[要件](../Requirement/requirement.md)）。

```
〇〇を使いやすくする
├─ △△のときに□□できる
│   └─ 〇〇の動きを××にする
└─ ◇◇の表示が読める
    └─ 表示を□□にする
```

- 葉の要件は、命題（成り立つか成り立たないかが決まる）である。何を作ればよいかが分かる程度にはっきりしていて、実装できる。
- 上の要件は、下の要件に分けたもので、下の要件がすべて成り立つときに成り立つ（すべてのかつ）。
- 「要件一つ」と言うときは、葉の要件のことである。
- 上の要件が満たされるかは、葉の命題がすべて成り立つかで決まる（`Issue.requirements_hold_of_atoms`）。理由が要るのは、「この分け方が、困りごとを言い表している」という部分だけで、これは承認者が判断する。

理由が要るのは、「この分け方が、困りごとを言い表している」という部分だけで、これは承認者が判断する。

### 二つの検証

「確かめる」には、二つを区別する。

| | 形式的に検証できる | 実動作で検証できる |
| --- | --- | --- |
| 意味 | 命題が成り立つことを、論証で示せる | 動かして観測した証拠で、命題が成り立つことを示せる |
| 例 | 型検査、証明、仕様からの導出 | テスト、CI、手で動かした確認 |

- 葉の要件に求めるのは、形式的に検証できること（`Proposition.Formal`）。一つひとつを実動作で検証できる必要はない。
- 実動作での検証は、葉より大きな単位で行うことがある（結合テストは、いくつかの葉をまとめて確かめる）。
- [検証](../Verification/verification.md)の「確かめた」（`Coverage.Checked`）は、実動作の証拠と、そこから命題を導く形式的な論証の組である。

### 要求の充足の根拠

要件が満たされたことは、次のように示す。

1. Issue は、葉が形式的に検証できる命題になるまで分けた要件を持つ（詰め終わった Issue）。
2. PR は、いくつかの命題を実動作で検証する（葉より大きな単位でもよい）。
3. 実動作で検証した命題から、要件が成り立つことを、形式的に示す。

承認者が判断するのは、2 の証拠が本当に観測されたかと、3 の論証が妥当か、である。モデルでは、要件（`Requirement`）は葉の命題（`Proposition`）か、下の要件に分けたもの（すべてのかつ）で、検証は要件ごとに確かめたか・確かめない理由を持つ。確かめない部分がなければ、成果物は正しい（`Verification.realizes_of_uncovered_nil`）。

## 構造化

Issue は、親子に分かれることがある。要件の木のある節目で、Issue を切ったものと言える。

```
親 Issue：なぜ（〇〇が使いづらい）
├─ 子 Issue：変更要件（〇〇の動きを××にする）
└─ 子 Issue：変更要件（△△の表示を□□にする）
```

- 子 Issue のなぜは、親の要件と、この要件を満たせば親にどう効くか。
- 順番は、Issue どうしに直接張らず、前提とする要件から導く。済んだ・Blocked・仕掛り可能は、成果物が変わるたびに変わるので、本文には書かず、導く。GitHub では、sub-issue の開閉と blocked by がこれに当たる（[このモデルと GitHub](../GitHub/github.md)）。
- 子の順番に循環があれば、互いに前提にしているので、一つの Issue に束ねるべきだった。
- 良い親 Issue であることは、一度満たせば終わりではない。PR のマージや Issue の書き換えのたびに確かめ、崩れていれば構造を直す。これは [Requestor](../Requestor/requestor.md) の務めである。
- 親 Issue の本文では、子の順番を図（Mermaid など）で構造だけを示し、済んだか・Blocked かは書かない。状態を本文に書くと、二か所に書くことになり、どちらかが古くなる。
- 親 Issue は、子の PR を親のブランチに集め、親の PR で振り返ってから main に入れる（[リポジトリ](../Repository/repository.md)・[PR](../PullRequest/pull-request.md)）。

### 束ね方

leaf の Issue は、読者（PR を作る人と承認する人）にとって、ちょうどよい単位に束ねる。

| 条件 | PR を作る人にとって | 承認する人にとって |
| --- | --- | --- |
| 変更が固まっている | 一度に作れる | 変更の表が短い |
| 実動作確認がしやすい | 一通りの確認で分かる | 検証の表が短い |

- 実動作で一緒に確かめる単位が、そのまま leaf の Issue の単位になる。
- 束ねた要件たちを一通りの動作確認で確かめ、そこから各要件が成り立つことを形式的に示せる、という形にする。

### 縦の分け方

要求を変える Issue は、なるべく e2e で表現する。開発の層で横に分けるより、縦に分ける。

| | 横に分ける | 縦に分ける |
| --- | --- | --- |
| 例 | backend だけの Issue と、frontend だけの Issue | backend と、それを使う frontend を一つの Issue に |
| 要件の言葉 | 内部の振る舞いになりがち | 要求の言葉で書ける |
| 実動作確認 | 使う人の立場では確かめられない | e2e で確かめられる |
| なぜとのつながり | 困りごとがどう解消するかが見えない | 満たせば困りごとの一部が解消する |
| 承認 | 承認しても、要件が満たされたかは分からない | 承認の時点で判断できる |

- 縦に分けると、変更は層をまたいで散らばる。ただ、要件に対しては、変更は一つの PR に固まっている。

### 良い Issue の形から外れる場合

ここまでの形（要求の言葉で書き、縦に分け、e2e で確かめる）は、良い Issue の既定の形である。PR が既定路線から外れるには理由が要るのと同じく、Issue がこの形から外れるにも理由が要る。

外れてよい理由の代表は、リポジトリの認知コスト（[開発者](../Developer/developer.md)たちがルールとソースを読む費用）を下げることである。

| 外れ方 | 認知コストをどう下げるか |
| --- | --- |
| 振る舞いを変えないリファクタリング | 実装やルールを読みやすくする |
| 設計ルールの変更 | ルールを覚える費用と、ソースを読む費用の釣り合いを変える |
| 共通の土台を先に作る | 同じ仕組みを機能ごとに作らずに済み、読むソースが減る |

- こうした Issue の要件は、使う人から見た振る舞いを持たず、「ルールに適合する」「振る舞いを変えない」といった命題になる。実動作での検証は、ビルドや CI になる。
- なぜの節には、困りごとの代わりに、どの認知コストがどう下がるかを書く。承認者は、それが外れてよい理由として妥当かを判断する。

## まだ定めていないこと

内容が親 Issue を表すことと、親 Issue の読者が目的を果たせることは、まだ定めていない。PR の側でも、親の PR と破棄の PR は内容が PR を表すことを持たないので、揃えるなら一緒に扱う。
