---
type: concept
title: PR
description: Issue に応えて、作った時点の成果物に対する実装の変更と範囲を持ち、承認を求めるもの。足りない部分を書かない PR は作れない。
tags: [development, pull-request]
sources:
  - resource: ./Model.lean
  - resource: ./Approver.lean
  - resource: ./Genre.lean
  - resource: ./Writer.lean
  - resource: ./Theorems.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-23T00:00:00Z" }
---

# PR

PR（`PullRequest`）は、Issue に応えて、作った時点の成果物（`base`）に対する実装の変更と、範囲を持つ。CI の結果と本文、本文の要約（タイトル）も持つ。

## 範囲

範囲（`PullRequest.Scope`）は、Issue のとおりか、変えたかのどちらか。変えたなら、変えた変更要件と、変えた理由を持つ。範囲を変えたのに理由を書かない PR は作れない。

## 本文

本文（`PullRequest.Body`）は、範囲・検証・見積もり・実装の理由を持つ。本文は Issue・作った時点の成果物・変更後の実装・CI 結果に依存する型なので、その変更の検証しか持てない（[検証](../Verification/verification.md)）。見積もりは既定路線の費用で、既定路線の実装はないので提案者が見積もる。

## 届けることと解決すること

- 届ける（`PullRequest.Delivers`）：変更後の成果物が正しく、ルールに適合する。
- 解決する（`PullRequest.Resolves`）：Issue の変更要件どおりに実現し、正しく、ルールに適合する。

範囲を変えていなければ、この二つは一致する（`PullRequest.delivers_iff_resolves`）。

## 承認

承認（`PullRequest.Approval`）は、人間が PR を受け入れる判断で、受け入れるかどうかの二値である。正しさ、理由と見積もりの妥当さ、要求の価値はここで判断する。範囲を変えた PR の承認は、その範囲の変更を認めることでもある。承認された PR だけがリポジトリの履歴に入る（[リポジトリ](../Repository/repository.md)）。

## 文書

PR は、承認者が読む文書として書く。[情報伝達](../../Documentation/communication.md)の考え方を PR に当てはめ、読者（承認者）・文書（種類）・書き手の側に分けて定める。

### 承認者（Approver.lean）

PR の文書の読者は、承認者という[役割](../../Documentation/Reader/Role/role.md)（`PullRequest.approver`）である。承認者の目的は、承認するかを判断すること（`PullRequest.Approver.purpose`）で、PR の伝えるべき部分の話題に答えが要る。逸脱がある PR では「なぜ外れてよいのか」が加わるので、承認者の役割は PR ごとに決まる。

承認者が答えを知りたい問い（話題、`PullRequest.Approver.Question`）は、PR のフィールドから立てる。

| 承認者の問い | 出どころ | 答える働き |
| --- | --- | --- |
| このPRは何をするのか | `title` | 要約 |
| 承認するか | PR そのもの | 判断してほしいこと |
| 何を変えるのか | `scope` の変更要件 | 範囲 |
| 実装をどう変えたか | `base` から `implementations` への差 | 変更 |
| 費用はどれくらいと見積もったか | `estimate` | 変更 |
| 変更後の振る舞いとルールを、それぞれ確かめたか | `verification`：変更後のすべての振る舞いとルールについて、確かめたか、確かめないか | 検証 |
| なぜ外れてよいのか | 範囲を変えた理由、確かめない理由、見積もりを超えたときの実装の理由 | 逸脱の理由 |

承認者が読まなければならない PR の部分（`PullRequest.Approver.parts`）は、タイトル・承認を求めること・範囲の変更要件・実装の変更・見積もり・検証・逸脱の理由一つずつである。逸脱の理由には、承認で読まなければならないもの（[費用](../Cost/cost.md)の逸脱）をすべて含める。

見積もりは、実装の理由が要るかどうかの基準である。基準を大きく書けば理由を書かずに済むので、承認者が水増しを確かめられるよう、超えたかどうかにかかわらずいつも問う。実装の費用の基準なので、変更の節が答える。

### 文書の種類（Genre.lean）

PR の文書の種類（`PullRequest.genre`）は、[文書の種類](../../Documentation/Document/Genre/genre.md)の考え方を PR に当てはめたもの。判断は承認するかしないかの二値なので、承認したら何を受け入れたことになるかを、範囲・変更・検証で過不足なく書く。

| 働き | 何をするか | 答える問い | ふさわしい文体 |
| --- | --- | --- | --- |
| 要約（`PullRequest.Move.summary`） | この PR が何をするかを示す（タイトル） | このPRは何をするのか | 言い切る、新しい語を導入しない |
| 判断してほしいこと（`PullRequest.Move.decision`） | 承認するか（逸脱の理由を受け入れるかも含む）について、何に答えればよいかを示す | 承認するか | 依頼する、はい／いいえで答えられる、新しい語を導入しない |
| 範囲（`PullRequest.Move.scope`） | 承認したら何を受け入れるかの境界を示す（応える Issue と、Issue から変えた点） | 何を変えるのか | 具体的 |
| 変更（`PullRequest.Move.change`） | 実装の変更の要点を示す | 実装をどう変えたか、費用はどれくらいと見積もったか | 具体的、箇条書き |
| 検証（`PullRequest.Move.verification`） | 正しいと信じてよい根拠を示す。変更後の振る舞いとルールを、確かめた・確かめないの状態つきで並べる（CI の結果は書き写さない） | 変更後の振る舞いとルールを、それぞれ確かめたか | 具体的、つながりを示す、表 |
| 逸脱の理由（`PullRequest.Move.deviation`） | 既定路線から外れてよい理由を示す（逸脱があるときだけ） | なぜ外れてよいのか | つながりを示す |

節はこの順に並べる（`PullRequest.genre` の `moves`）。判断してほしいことを要約の直後に置くのは、承認者が何を判断するために読むのかを先に知らせるためである。逸脱の理由は逸脱があるときだけ、最後に置く（省いてよい働き、`optional`）。節をまたいでは、Issue と同じ語を使い、言い直さない。

### 書き手（Writer.lean）

書き手（`PullRequest.writer`）は、承認者が読まなければならない部分を、内容として述べる。内容が PR を表す（`PullRequest.Describes`）とは、次のこと。

- 伝えるべき部分のそれぞれについて、それを述べる事柄（`PullRequest.States`）が内容にあり、その事柄の話題は部分の話題である。
- 内容には、どの部分も述べない事柄がない。

### 定理（Theorems.lean）

| 定理 | 意味 |
| --- | --- |
| `PullRequest.Describes.deviation_mem` | 逸脱がある PR を表す内容を、書き手が意味を保ち種類に従って節にした文書には、逸脱の理由の節がある。種類では省いてよい節が、PR を表すことで必須になる |
| `PullRequest.Describes.fulfilled` | PR を表す内容を理解したモデルは、承認者の目的を果たせる。内容が部分ごとにその話題に答える事柄を持つので、理解すれば承認者の必要とする話題を網羅する |
| `PullRequest.Describes.fulfills` | 承認者が文書を読み終えたモデルで内容を理解できれば、受け入れの条件の「目的を果たせる」が成り立つ |

書き手の側の性質（内容が PR を表す）と、読者の側の性質（目的を果たせる）が、こうしてつながる。
