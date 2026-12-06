---
type: concept
title: 成果物
description: 開発者が作り保守するもの。要件・振る舞い・ソース・設計ルールからなり、正しさとルールへの適合を問える。要件は、下の要件に分けられ、葉の命題に行き着く。変更要件は、要件・振る舞い・ルールの変え方を持つ。
tags: [development, artifact]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-29T00:00:00Z" }
---

# 成果物

成果物（`Artifact`）は、開発者が作り、保守するもの。次の4つからなる。

| 構成 | 意味 | 何と関係するか |
| --- | --- | --- |
| 取り込まれた要件（`Artifact.requirements`） | 成果物が満たすべき条件（[要件](../Requirement/requirement.md)） | 成果物で成り立つ |
| 振る舞い（`Behavior`） | 成果物が何をするか | 実装全体（`Artifact.code`）が振る舞いを実現する |
| ソース（`Source`） | コード（`Implementation`）とコメント（`Comment`） | |
| 設計ルール（`Rule`） | ソースが従う決まり。要件でも振る舞いでもない | ソース一つずつがルールに適合する |

成果物が持つ要件は、PR で取り込まれた要件である。要件が成果物で成り立つか（`Requirement.Holds`）は、葉の命題がすべて成り立つか（`Proposition.Holds`）で決まり、成果物について言うので、ここに置く。

## ソース

ソース（`Source`）は、コード（`Source.code`、実装 `Implementation`）と、それに添えるコメント（`Source.comments`）からなる。成果物は、ソースの並び（`Artifact.sources`）を持つ。

コードとコメントは、扱いが分かれる。

| | コード | コメント |
| --- | --- | --- |
| 振る舞いを実現する | する | しない |
| 設計ルールに適合する | する | する |
| 開発者が読む費用がかかる（[開発者](../Developer/developer.md)） | かかる | かかる |

振る舞いは複数の実装の協調で実現されるので、ソースのコード全体（実装全体、`Artifact.code`）を相手にする。設計ルールは各ソースの書き方の決まりなので、ソース一つずつ（コードとコメント）を相手にする。

## 正しさと適合

成果物については、二つの性質を問える。

- 正しい（`Artifact.Correct`）：どの要件も成果物で成り立ち、どの振る舞いも実装全体が実現する。
- 適合する（`Artifact.Conforms`）：どのソースも（コードもコメントも）、すべての設計ルールに適合する。

どちらも成果物が持つかもしれないし持たないかもしれない性質で、構造体のフィールドにはしない。バグのある成果物や、ルールに違反している成果物も表せるようにするためである。

## 変更要件

変更要件（`Artifact.ChangeRequest`）は、要件・振る舞い・設計ルールをどう変えるかを持つ。ソースの変更は持たない。変更前の状態ではなく変え方（関数）として持つので、どの時点の成果物にも当てられる（`Artifact.ChangeRequest.apply`）。Issue と PR の範囲は、この変更要件を持つ（[Issue](../Issue/issue.md)、[PR](../PullRequest/pull-request.md)）。

変更要件は、提案する要件（`Artifact.ChangeRequest.proposed`）も、変え方とは別に、要件として持つ。要件の変え方は、どの時点の要件の並びに当てても、提案する要件を加える（`Artifact.ChangeRequest.proposed_mem`）。そのため、変更要件を当てた成果物は、提案した要件を取り込まれた要件として持つ（`Artifact.ChangeRequest.proposed_mem_apply`）。変え方は、ほかの要件を外すこともできる。
