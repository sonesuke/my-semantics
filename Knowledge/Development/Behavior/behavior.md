---
type: concept
title: 振る舞い
description: 振る舞いは操作で、状態と引数をとり、新たな状態を返す。ここではログイン画面を例に、因子と水準・前提・期待値の表を示し、照合・ユースケース・割り方への道を案内する。
tags: [development, behavior, verification]
sources:
  - resource: ./Model.lean
  - resource: ../Observation/Model.lean
  - resource: ../Need/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# 振る舞い

期待される振る舞い（`Behavior`）は仕様の側に、観測される振る舞いは実装全体の側にある。定義と理由は `Model.lean` の docstring が正本で、ここには例と、ほかのフォルダへの道だけを書く。

## Lean で読むもの

- `Model.lean`：`Level`・`Factor`・`Factor.Fits`・`Factor.Case`・`Factor.cases`・`Factor.mem_cases`・`Behavior`・`Behavior.Case`・`Behavior.cases`・`Behavior.mem_cases`・`Behavior.expect`・`Behavior.restrict`・`Behavior.cases_map_val`・`Behavior.cases_restrict`・`Behavior.cases_restrict_length`・`Behavior.level`
- 外から見える振る舞いの変化（`Model.lean`）：`Behavior.Exposed`・`Behavior.Change`・`Behavior.Change.name`・`Behavior.Change.Exposed`・`Behavior.changes`・`Behavior.changes_self`・`Behavior.NamesDistinct`・`Behavior.changes_names_nodup`・`Behavior.changes_replace`・`Behavior.changes_restrict`・`Behavior.changes_replace_exposed`
- 期待される振る舞いのドキュメント（`Model.lean`）：`Behavior.Reader.Question.factors`・`Behavior.Reader.Question.expected`・`Behavior.Move.factors`・`Behavior.Move.expected`・`Behavior.genre`。因子と水準の働きは、ユースケースのドキュメントも使う：`Need.genre`（[要求](../Need/need.md)）
- 断面の振る舞いの名前が重ならない条件は、[成果物](../Artifact/artifact.md)に置く：`Artifact.BehaviorsNamed`
- 外から見える変化の数で、割り方の外の巻き込みを見込むのは、[割り方](../Split/split.md)である：`Task.outerReach`
- 観測と照合は、[観測](../Observation/observation.md)の `Model.lean` に置く：`Implementation.observe`・`Behavior.RealizedBy`
- 状態と引数の組一つずつの照合を確かめるのは、[検証](../Verification/verification.md)である：`Behavior.Matches`
- 振る舞いを畳み込む使い方は、[ユースケース](../UseCase/use-case.md)である：`UseCase`・`UseCase.Step`・`Behavior.apply`
- 初期状態から着ける状態と、着けない状態を前提の外に出すことは、[ユースケース](../UseCase/use-case.md)の `Model.lean` に置く：`Behavior.Reachable`・`Behavior.restrictTo`・`Behavior.reachable_restrict`・`UseCase.coherent_restrict`
- 期待される振る舞いのドキュメントを、ほかの仕様のドキュメントとどう並べ、どう参照するかは、[成果物](../Artifact/artifact.md)の「仕様のドキュメントの種類」にある。

## 例：ログイン画面

### 因子・水準・状態・引数

| 名前 | 例 |
| --- | --- |
| 因子 | ID 欄、パスワード欄、ログイン中の人 |
| 水準 | 空、john、なし |
| 状態 | ID 欄 = john、パスワード欄 = john のもの、ログイン中の人 = なし |
| 引数 | 入れる ID = john |

入れる ID の水準 john・alice・空は、任意の文字列という無限にある入力の代表値である。

### 前提

| 振る舞い | 前提 |
| --- | --- |
| 送る | ログイン画面が出ている |
| ID を入れる | ログイン画面が出ていて、入れる ID が空でない |

### 期待値

「送る」は引数をとらない。

| 状態（ID 欄・パスワード欄・ログイン中の人） | 期待値（ID 欄・パスワード欄・ログイン中の人） |
| --- | --- |
| john・john のもの・なし | john・john のもの・john |
| john・alice のもの・なし | john・alice のもの・なし |
| 空・john のもの・なし | 空・john のもの・なし |

「ID を入れる」は、引数（入れる ID）をとる。

| 状態（ID 欄・パスワード欄・ログイン中の人） | 引数（入れる ID） | 期待値（ID 欄・パスワード欄・ログイン中の人） |
| --- | --- | --- |
| 空・空・なし | john | john・空・なし |
| 空・空・なし | alice | alice・空・なし |
| john・空・なし | alice | alice・空・なし |

## まだ決めていないこと

- 外から見えるかを、人の判定ではなく、ユースケース（e2e で観測する高さ）に現れるかで決めるか。
- 観測の高さ（ユースケースは e2e、振る舞いは単体）と、振る舞いの抽象度（`Behavior.level`）を、事実の抽象度（`Fact.level`）とつなぐか。
- 期待される振る舞いを書く言語。モデルは言語によらない形で定める。TLA+ なら、変数が因子、その値の範囲が水準、行い（action）が振る舞いに当たり、モデル検査器（TLC）が状態をすべてたどる。このリポジトリで使うかは、制約（正本は Lean で書く）とあわせて決める。
- 初期状態を仕様に持たせるか。今は、着ける状態を、仕様の書き手が与える初期状態の述語から定め、仕様（`Artifact.Spec`）には持たせない。
- 前提の外で実装が何をするか（その操作ができないことを確かめるか）。このモデルでは確かめない。外から見える操作では、前提の外の動きを確かめないことが、取り返しのつかない穴になり得る。
- 幅のある期待値（「この範囲に収まればよい」など）。
