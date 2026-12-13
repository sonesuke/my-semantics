---
type: concept
title: ユースケース
description: 使い方を表す。始まりの状態（水準の列）を受け取り、振る舞いをガードを満たす道筋で順に畳み込んで、期待値（終わりの状態）に着く。初期状態から着けない状態を振る舞いのガードの外に出しても、ユースケースは噛み合ったままである。振る舞いがシステムが何をするかを表すのに対し、ユースケースはそれをどう使うかを表す。
tags: [development, use-case, behavior]
sources:
  - resource: ./Model.lean
  - resource: ../Actor/Model.lean
  - resource: ../Artifact/Model.lean
  - resource: ../Observation/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-10T00:00:00Z" }
---

# ユースケース

ユースケースは、y = f1 (f2 (f3 x)) のように、具体的な状態に[振る舞い](../Behavior/behavior.md)を、それぞれ引数を渡して順に当てていく様である。x が始まりの状態、f3・f2・f1 が振る舞いの列、y が期待値（終わりの状態）に当たる。[要求](../Need/need.md)の目的は、ユースケースで実現される。

## Lean で読むもの

- `Model.lean`：`Behavior.Allows`・`Behavior.apply`・`UseCase.Step`・`UseCase.Step.apply`・`UseCase.WalksFrom`・`UseCase`・`UseCase.behaviors`・`UseCase.planned`・`UseCase.Walks`・`UseCase.Coherent`・`Actor.Known`・`Actor.Known.Represents`・`UseCase.KnowsSubject`・`Behavior.restrict`・`Behavior.Reachable`・`Behavior.restrictTo`・`UseCase.restrictTo`
- [観測](../Observation/observation.md)の `Model.lean`：`UseCase.Step.observe`・`UseCase.observe`・`UseCase.RealizedBy`

## 振る舞いとユースケース

| | 振る舞い | ユースケース |
| --- | --- | --- |
| 表すもの | システムが何をするか | それをどう使うか |
| 因子 | 変数のまま扱う | 具体的な水準の列（始まりの状態）から始まる |
| 引数 | 変数のまま扱う | 一歩ごとに、渡した具体的な引数を持つ |
| 操作 | 一つ | 列。順に当てる |
| 期待値 | 状態と引数の組ごとの、操作のあとの状態 | 終わりの状態 |

## 例

ログイン画面の「利用者がログインする」は、目的が「ログインする」で、たとえば次の流れを持つ。

| 主体 | 始まりの状態（ID 欄・パスワード欄・ログイン中の人） | 振る舞いの列（渡した引数） | 期待値 |
| --- | --- | --- | --- |
| john | 空・空・なし | ID を入れる（john） → パスワードを入れる（john のもの） → 送る | john・john のもの・john |
| john | 空・空・なし | ID を入れる（john） → 送る | john・空・なし |

主な流れの順番は、振る舞いの列として断面に残る。どの値を渡したかは、列の一歩ごとに読める。同じ「ID を入れる」でも、渡す値が違えば別の流れになる。主体の john は、利用者（[アクター](../Actor/actor.md)）の値で、ユースケースの起点として語られる。主な流れでは、終点で因子「ログイン中の人」が john を表す水準をとり、システムが主体を知る（`UseCase.KnowsSubject`）。その水準は、利用者の値 john との対応（`Actor.Known`）で結ぶので、表の期待値の john は、主体の john と別に書いたものではない。

## ほかとのつながり

- 列のどの振る舞いも実現されていれば、振る舞いと噛み合うユースケースは実現されている。振る舞いを単体で確かめた結果から、ユースケースの実現を論証で導ける。
- ユースケースの期待値と、振る舞いの期待値を畳み込んだ状態が食い違うと、仕様が同じ使い方に二通りの終わりの状態を言う。また、道筋でガードの外の操作を通ると、仕様が「できない」と言う操作を使うことになる。断面では、どのユースケースも噛み合うことを求める（`Artifact.UseCasesCoherent`）。
- 噛み合うユースケースはガードを満たす道筋だけを通るので、振る舞いをガードを満たす組で確かめた結果から、ユースケースの実現を導ける。
- ユースケースのドキュメントは、流れの節で振る舞いを名前で参照し、その期待値を書き写さない（[成果物](../Artifact/artifact.md)の「仕様のドキュメントの種類」）。

## 初期状態から着けない状態

初期状態から、振る舞いの操作をガードを満たす組で順に当てて着ける状態を、着ける状態と呼ぶ（`Behavior.Reachable`）。初期状態は、仕様の書き手が述語として与える。どの振る舞いのガードを着ける状態に絞っても、着ける状態は変わらない（`Behavior.reachable_restrict`）。初期状態から始まり、列の振る舞いがその並びにある噛み合うユースケースは、ガードを絞っても噛み合ったまま（`UseCase.coherent_restrict`）である。そのため、着けない状態は、確かめない理由を書かずに、[振る舞い](../Behavior/behavior.md)のガードの外に出せる。

## まだ決めていないこと

- 初期状態を仕様に持たせるか。今は、着ける状態を、仕様の書き手が与える初期状態の述語から定め、仕様（`Artifact.Spec`）には持たせない。
