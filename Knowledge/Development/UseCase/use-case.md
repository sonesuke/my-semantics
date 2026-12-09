---
type: concept
title: ユースケース
description: 使い方を表す。始まりの状態（水準の列）を受け取り、振る舞いを順に畳み込んで、期待値（終わりの状態）に着く。振る舞いがシステムが何をするかを表すのに対し、ユースケースはそれをどう使うかを表す。
tags: [development, use-case, behavior]
sources:
  - resource: ./Model.lean
  - resource: ../Artifact/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-09T00:00:00Z" }
---

# ユースケース

ユースケースは、y = f1 (f2 (f3 x)) のように、具体的な状態に[振る舞い](../Behavior/behavior.md)を順に当てていく様である。x が始まりの状態、f3・f2・f1 が振る舞いの列、y が期待値（終わりの状態）に当たる。[要求](../Need/need.md)の目的は、ユースケースで実現される。

## Lean で読むもの

- `Model.lean`：`Behavior.apply`・`Behavior.apply_self`・`UseCase`・`UseCase.planned`・`UseCase.Coherent`
- 観測される畳み込みとの照合は、実装を持つ[成果物](../Artifact/artifact.md)の `Model.lean` に置く：`UseCase.observe`・`UseCase.RealizedBy`・`UseCase.realizedBy_of_behaviors`

## 振る舞いとユースケース

| | 振る舞い | ユースケース |
| --- | --- | --- |
| 表すもの | システムが何をするか | それをどう使うか |
| 因子 | 変数のまま扱う | 具体的な水準の列（始まりの状態）から始まる |
| 操作 | 一つ | 列。順に当てる |
| 期待値 | 引数の状態ごとの、新たな状態 | 終わりの状態 |

## 例

ログイン画面の「利用者がログインする」は、目的が「ログインする」で、たとえば次の流れを持つ。

| 始まりの状態（ID 欄・パスワード欄・ログイン中の人） | 振る舞いの列 | 期待値 |
| --- | --- | --- |
| 空・空・なし | ID に john を入れる → john のパスワードを入れる → 送る | john・john のもの・john |
| 空・空・なし | ID に john を入れる → 送る | john・空・なし |

主な流れの順番は、振る舞いの列として断面に残る。

## ほかとのつながり

- 列のどの振る舞いも実現されていれば、振る舞いと噛み合うユースケースは実現されている。振る舞いを単体で確かめた結果から、ユースケースの実現を論証で導ける。
- ユースケースの期待値と、振る舞いの期待値を畳み込んだ状態が食い違うと、仕様が同じ使い方に二通りの終わりの状態を言う。断面では、どのユースケースも噛み合うことを求める（`Artifact.UseCasesCoherent`）。
- ユースケースのドキュメントは、流れの節で振る舞いを名前で参照し、その期待値を書き写さない（[成果物](../Artifact/artifact.md)の「仕様のドキュメントの種類」）。
