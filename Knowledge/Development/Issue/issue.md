---
type: concept
title: Issue
description: Task の計画を実装する人と承認者に伝える文書。構造化 Issue は、子 Task の分け方と着手順を伝える。
tags:
  - development
  - issue
  - requirement
sources:
  - resource: ./Model.lean
  - resource: ./Reader.lean
  - resource: ./Genre.lean
  - resource: ./Writer.lean
generated:
  by: google/gemini-4-neon
  at: "2026-12-19T09:58:25Z"
---

# Issue

Issue は、[Task](../Task/task.md) の計画を伝える文書である。要求の理由と変更要件は、その Task の目的として伝える。書き手は [Requestor](../Requestor/requestor.md)、読者は実装する人（[開発者](../Developer/developer.md)）と [PR の承認者](../PullRequestApprover/pull-request-approver.md)である。ファイルの変更は [PR](../PullRequest/pull-request.md) が持つ。

ここでは、Task の内容を実装する人と承認者にどう伝えるかを扱う。作業をどう分け、どんな単位で束ねるかは Task のページで扱う。本文とコメントの使い分けは、GitHub の機能の使い方なので、[このモデルと GitHub](../GitHub/github.md) で述べる。

## 変更の Issue とリファクタリングの Issue

|            | 変更の Issue（`Task.Kind.change`）             | リファクタリングの Issue（`Task.Kind.refactoring`）                                       |
| ---------- | ---------------------------------------------- | ----------------------------------------------------------------------------------------- |
| 持つもの   | 変更要件（なぜを含む）と作業領域               | なぜ（作業領域の読む費用が高いこと）と作業領域                                            |
| 縛り       | 要件が成り立つ                                 | 仕様を変えない（`PullRequest.Keeps`、条件の段）                                           |
| 終わったか | 要件が成り立つ（`PullRequest.Resolves`、条件） | 縛りを守り、作業領域のソースの費用が変更前より大きくない（`PullRequest.Refactors`、程度） |

- リファクタリングの Issue は、変更要件を持たない。費用を要件にすると程度に線を引くことになり、[規則の強さ](../../Discipline/discipline.md)と食い違うためである。振る舞いを変えたいなら、変更の Issue にする（[リファクタリング](../Refactoring/refactoring.md)）。
- Issue の理由は要求の価値を述べ、PR の既定路線を定める（[既定路線と逸脱](../Deviation/deviation.md)）。Issue の作業領域（`Issue.workArea`、[成果物](../Artifact/artifact.md)）は、PR が整えてよい変更の周りを渡す。「範囲」は PR が引き受ける変更要件の意味で使うので、触れてよい場所は作業領域と呼ぶ。

## 本文の書き方

品質保証以外の leaf の Issue の本文は、[情報伝達](../../Documentation/documentation.md)の考え方を当てはめた文書の種類（`Issue.leafGenre`）に従う。節は、なぜこの変更を求めるか・前提・変更要件・範囲の外・作業領域の順に並べる。

- 要件は、一つずつ、満たされたかを判断できる形で、箇条書きで書く。振る舞いから来る要件は、その振る舞いの言葉で書く。
- 前提と範囲の外は、変更要件の節の中の段落でなく、節として持つ。前提は、実装する人が始められるかを先に知れるよう、変更要件より前に置く。前提の節には、前提とする要件と、待つリファクタリングの Issue の両方を書く（`Issue.Leaf.parts`）。
- 作業領域の節は省けない。Task はいつも作業領域を持ち、実装する人はどこまで整えてよいかを、承認者は PR が作業領域の外に触れたか（`PullRequest.OutOfWorkArea`）を、[プロジェクトマネージャー](../ProjectManager/project-manager.md)は先にリファクタリングを置くべきか（`Issue.RefactoringFirst`）を、作業領域から知るためである。
- 承認者の「Issueは何を求めているのか」は、[PR の承認者](../PullRequestApprover/pull-request-approver.md)の問いと同じ問い（`PullRequest.Approver.Question.requested`）を使う。答えの要件一つずつは、PR の範囲の表の行になる（[PR](../PullRequest/pull-request.md)）。
- Issue と PR で同じ語を使い、言い直さない。

## 詰め方

Issue は、一度書いたら終わりの文書ではない。本文は、なぜだけの状態から始まり、変更要件が書き足され、詰められていく。

| 段階       | 本文             | 例                                                     |
| ---------- | ---------------- | ------------------------------------------------------ |
| 起票       | なぜだけ         | 〇〇が使いづらい。なんとかしてほしい                   |
| 詰め終わり | なぜと、変更要件 | なぜ：〇〇が使いづらい。変更要件：〇〇の動きを××にする |

- 詰め終わっても、起票したときの困りごとは消えずに、なぜとして残る。
- 変更要件が、満たされたかを判断できる形になったら、PR を承認できる。モデルでは、どの葉の命題も形式的に検証できる Issue を、詰め終わった Issue（`Issue.Refined`）とする。
- PR は、承認の時点の Issue に応える。PR を進めながら、Issue の本文も一緒に詰めていってよい。
- 誰が本文を書き換えてよいか、書き換えをどう見張るかは、権限と統制の問題で、ここでは扱わない。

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

|      | 形式的に検証できる                 | 実動作で検証できる                                 |
| ---- | ---------------------------------- | -------------------------------------------------- |
| 意味 | 命題が成り立つことを、論証で示せる | 動かして観測した証拠で、命題が成り立つことを示せる |
| 例   | 型検査、証明、仕様からの導出       | テスト、CI、手で動かした確認                       |

- 葉の要件に求めるのは、形式的に検証できること（`Proposition.Formal`）。一つひとつを実動作で検証できる必要はない。
- 実動作での検証は、葉より大きな単位で行うことがある（結合テストは、いくつかの葉をまとめて確かめる）。
- [検証](../Verification/verification.md)の「確かめた」（`Coverage.Checked`）は、実動作の証拠と、そこから命題を導く形式的な論証の組である。

### 要件の充足の根拠

要件が満たされたことは、次のように示す。

1. Issue は、葉が形式的に検証できる命題になるまで分けた要件を持つ（詰め終わった Issue）。
2. PR は、いくつかの命題を実動作で検証する（葉より大きな単位でもよい）。
3. 実動作で検証した命題から、要件が成り立つことを、形式的に示す。

承認者が判断するのは、2 の証拠が本当に観測されたかと、3 の論証が妥当か、である。モデルでは、要件（`Requirement`）は葉の命題（`Proposition`）か、下の要件に分けたもの（すべてのかつ）で、検証は要件ごとに論証したか・示さない理由を持つ。変更前の振る舞いが実現され、検査設計の網羅と省略なし・品質保証の項目がそろったうえで検証に確かめない部分がなければ、成果物は正しい（`Verification.realizes_of_uncovered_nil`）。

## 構造化

構造化 Issue では、親の目的を子 Task にどう分けたかと、その作業をどの順番で進められるかを伝える。実装する人は親の本文から、自分が引き受ける子と、先に必要なものを確かめられる。

```
親 Issue：なぜ（〇〇が使いづらい）
├─ 子 Issue：変更要件（〇〇の動きを××にする）
└─ 子 Issue：変更要件（△△の表示を□□にする）
```

- 子 Issue のなぜは、親の要件と、この要件を満たせば親にどう効くか。
- 順番は、Task が前提とする要件と、計画が待つリファクタリング（`Issue.waitsFor`、[Task](../Task/task.md) の `Task.Plan`）から導く。済んだ・Blocked・仕掛り可能は、今の成果物とマージの記録から導く。GitHub では、sub-issue の開閉と blocked by がこれに当たる（[このモデルと GitHub](../GitHub/github.md)）。
- 子の順番に循環があれば、互いに前提にしているので、一つの Issue に束ねるべきだった。
- 良い親 Issue であることは、一度満たせば終わりではない。PR のマージや Issue の書き換えのたびに [プロジェクトマネージャー](../ProjectManager/project-manager.md) が確かめ、崩れていれば [Requestor](../Requestor/requestor.md) が構造を直す。
- 親 Issue の本文では、子の順番を図（Mermaid など）で構造だけを示し、済んだか・Blocked かは書かない。状態を本文に書くと、二か所に書くことになり、どちらかが古くなる。
- 親 Issue は、子の PR を親のブランチに集め、親の PR で振り返ってから main に入れる（[リポジトリ](../Repository/repository.md)・[PR](../PullRequest/pull-request.md)）。

- Task が既定の形から外れる理由を持つときは、「なぜ」の節で伝える。作業そのものを求める理由と、今回その単位や要件の言葉を選んだ理由は、読者がそれぞれを判断できるように書く。

## まだ定めていないこと

内容が親 Issue を表すことと、親 Issue の読者が目的を果たせることは、まだ定めていない。PR の側でも、親の PR と破棄の PR は内容が PR を表すことを持たないので、揃えるなら一緒に扱う。

作業領域の節の書き方（パスで書くか、ディレクトリで書くか）と、親 Issue の作業領域の節、親の作業領域と子の作業領域の関係も、まだ定めていない。

## 修正を子に分けたあとに読むもの

[品質保証](../QualityAssurance/quality-assurance.md)で欠陥が見つかったら、何を確かめて見つけたかは元の Issue に、どう変えるかは修正の子に書く。元の Issue を子の順番の説明に書き換えると、出す版を判断する人が実施の結果を読めなくなる。

## Lean で読むもの

- `Model.lean`：`Issue`・`Issue.task`・`Issue.changeRequest`・`Issue.Refactoring`・`Issue.requirements`・`Issue.atoms`・`Issue.Refined`・`Issue.taskPlan`・`Issue.Leaf`・`Issue.Covered`・`Issue.DoneAt`・`Issue.BlockedAt`・`Issue.StartableAt`・`Issue.HealthyAt`・`Issue.waitsFor`・`Issue.HasPrerequisites`
- `Reader.lean`：`Issue.leafReader`・`Issue.parentReader`・`Issue.reader`・`Issue.Leaf.Reader.Question.*`・`Issue.Reader.Question.*`
- `Genre.lean`：`Issue.leafGenre`・`Issue.parentGenre`・`Issue.QA.Move.scope`・`Issue.QA.Move.results`・`Issue.QA.Move.reuse`・`Issue.QA.Move.defects`・`Issue.qaGenre`・`Issue.genre`・`Issue.document`・`Issue.StatesProgress`・`Issue.Diagrammed`
- `Writer.lean`：`Issue.Leaf.parts`・`Issue.Leaf.Describes`・`Issue.leafWriter`
