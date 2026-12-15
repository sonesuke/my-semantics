---
type: concept
title: 検証
description: 変更後の振る舞いの、ガードを満たす組み合わせごとに、観測が期待値と同じであることを確かめたか、確かめない理由を持つ。加えた外から見える振る舞いは、自動の証拠に頼らず、実動作の証拠だけで確かめる。変更後のユースケースは、畳み込みの照合で必ず確かめる。要件は、確かめた振る舞いから論証したか、示さない理由を持つ。足りない部分を書かずに済ませることはできない。確かめない部分がなければ、成果物は正しい。設計ルールへの適合は、別の検査が確かめる。
tags: [development, verification]
sources:
  - resource: ./Model.lean
  - resource: ../Behavior/Model.lean
  - resource: ../UseCase/Model.lean
generated: { by: "openai/gpt-6.3-astra", at: "2026-12-14T14:49:00Z" }
---

# 検証

操作を試した結果を期待値と照らすときは `Behavior.Matches`、その結果から[要件](../Requirement/requirement.md)が成り立つと言えるかを調べるときは `Requirement.ArguedFrom` を読む。変更したソースが設計ルールを守るかは[適合の検査](../Conformance/conformance.md)に進む。

想定した列を実行した結果は `UseCase.Matches` から[観測](../Observation/observation.md)の `UseCase.RealizedBy` へ進む。どちらの実装も仕様を満たすとき、誰が何回使うかで選び分ける条件は[妥当性確認](../Validation/validation.md)の `Validation.Outcome.Better` から読める。

## 振る舞いとユースケースの段

| 対象 | 確かめ方 | 段 | 確かめないとき |
| --- | --- | --- | --- |
| 振る舞いの組み合わせ | 一回当てた照合（y = f1 x）でも、畳み込んだ照合（y = f1 (f2 x)）でもよい | 逸脱＋理由 | 理由を持てば出荷できる |
| 加えた外から見える振る舞いの組み合わせ | 自動の証拠を使わず、実動作の証拠だけで照合する | 逸脱＋理由 | 理由を持てば出荷できる。理由は承認者が読む |
| ユースケース | 畳み込みの照合 | 条件 | 出荷できない |

- ユースケースは使い方そのものであり、満たさなければシステムは出荷できない。振る舞いは、ユースケースを実現する手段の側にある。
- 振る舞いの一部を理由つきで確かめずにおくと、f2 も f1 も確かめた組み合わせでは期待値どおりなのに、f2 x が f1 の確かめていない組み合わせに落ちることがある。このとき、使い方の道筋は確かめられていない。ユースケースを畳み込みの照合で必ず確かめるのは、このためでもある。
- ユースケースを一回照合すると、その道筋で通った振る舞いの組み合わせの証拠にもなる。

## 外から見える振る舞いは自動の証拠に任せない

外から見える振る舞いの変化は、本番に出ると、利用者の操作やデータが残るので戻せない（[割り方](../Task/task.md)の外の巻き込み）。自動の証拠は、期待値をどう書いたかまでしか確かめないので、期待値の書き違いは、自動の証拠では見つからない。そこで、変更前になく変更後にある外から見える振る舞い（`Artifact.Diff.ExposedAdded`）の組み合わせは、自動の証拠が含んでいても、人が実動作で確かめる。

| 振る舞い | 確かめたで使ってよい自動の証拠（`Verification.trusted`） |
| --- | --- |
| 加えた外から見える振る舞い | なし。実動作の証拠だけ |
| それ以外 | 自動の証拠をすべて |

そのため、加えた外から見える振る舞いは、確かめない組み合わせがなければ、自動の証拠が観測されたことを前提にせずに実現されている（`Verification.exposedAdded_realized`）。確かめない理由を持てるのは、ほかの組み合わせと同じ（逸脱の段）で、その理由は確かめない部分（`Verification.uncovered`）として承認者が読む。この確かめは、割り方では人が確かめる費用に数える（`Task.checkCost`）。

## 確かめた組み合わせから要件と PR をたどる

- 組み合わせは、状態の因子と引数の因子の水準を掛け合わせ、ガードを満たすものを残した一覧（`Behavior.cases`）から取る。一覧にはガードを満たすどの組み合わせもあるので、一覧をすべて確かめれば、振る舞いは実現されている。組み合わせが多すぎて確かめないものは、理由を持つ。
- 同じ証拠（e2e テストなど）を、いくつもの組み合わせの確かめたで使ってよい（[Issue](../Issue/issue.md) の「二つの検証」）。CI のように自動で確かめられた証拠は、加えた外から見える振る舞いのほかでは、書き写さずに使える。
- 確かめない組み合わせも示さない要件もなければ、要件が成り立つ（`Verification.requirements_hold`）。これが要件の充足の根拠になる（[要件](../Requirement/requirement.md)）。ユースケースの実現は、畳み込みの照合が根拠になり、確かめない理由の有無によらず検証から言える（[ユースケース](../UseCase/use-case.md)）。
- 確かめない部分の理由は、PR の逸脱として承認の費用に加わる（[PR](../PullRequest/pull-request.md) の「既定路線と逸脱」）。

## まだ決めていないこと

- 変える振る舞いのうち、変える前だけが外から見え、変えた後は外から見えないもの（`Behavior.Change.Exposed` の `modify` で古い側だけが外から見える）は、外の巻き込みには数えるが、人が実動作で確かめる対象には入れない。外から観測できない振る舞いは、外から実動作で確かめられないため。外から見えなくなったことを人がどう確かめるかは、まだ決めていない。
- ガードの外で実装が何をするか（その操作ができないことを確かめるか）。このモデルでは確かめない。外から見える操作では、ガードの外の動きを確かめないことが、取り返しのつかない穴になり得る。

## Lean で読むもの

- `Model.lean`：`Evidence`・`Evidence.Observed`・`Evidence.Exercises`・`Coverage.Checked`・`Coverage`・`Coverage.justifications`・`Factor.cases`・`Behavior.cases`・`Requirement.ArguedFrom`・`Argued`・`Argued.justifications`・`Behavior.Matches`・`UseCase.Matches`・`Artifact.Diff.ExposedAdded`・`Verification.trusted`・`Verification`・`Verification.behaviorJustifications`・`Verification.uncovered`
