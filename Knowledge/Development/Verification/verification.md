---
type: concept
title: 検証
description: 変更後の振る舞いの、前提を満たす組み合わせごとに、観測が期待値と同じであることを確かめたか、確かめない理由を持つ。加えた外から見える振る舞いは、自動の証拠に頼らず、実動作の証拠だけで確かめる。変更後のユースケースは、畳み込みの照合で必ず確かめる。要件は、確かめた振る舞いから論証したか、示さない理由を持つ。足りない部分を書かずに済ませることはできない。確かめない部分がなければ、成果物は正しい。設計ルールへの適合は、別の検査が確かめる。
tags: [development, verification]
sources:
  - resource: ./Model.lean
  - resource: ../Behavior/Model.lean
  - resource: ../UseCase/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-10T00:00:00Z" }
---

# 検証

検証（`Verification`）は、差分の変更後について、期待される振る舞いと観測される振る舞いが同じであることを、組み合わせ一つずつ確かめる（`Behavior.Matches`、[振る舞い](../Behavior/behavior.md)）。組み合わせは、前提（ガード）を満たす、状態と、操作が受け取る値（引数）の組である。前提の外の組は、操作ができず期待値を持たないので、確かめる組にも、確かめない理由を書く組にも現れない。要件は観測できないので、直接は確かめず、確かめた振る舞いから論証で導く（`Requirement.ArguedFrom`）。設計ルールに適合することは、期待と観測の照合ではないので、検証とは別の[適合の検査](../Conformance/conformance.md)が確かめる。変更後のどの振る舞いの組み合わせにも、確かめたか、確かめない理由を持つかのどちらかを、どの要件にも、論証したか、示さない理由を持つかのどちらかを持たせる（逸脱＋理由の段、`Admits`、[規則の強さ](../../Discipline/discipline.md)）。

## Lean で読むもの

`Model.lean` に、次の順で置いている。

- 証拠と確かめた：`Evidence`・`Evidence.Observed`・`Evidence.Exercises`・`Coverage.Checked`・`Coverage`・`Coverage.justifications`
- 要件の論証：`Requirement.ArguedFrom`・`Argued`・`Argued.justifications`・`Argued.holds_of_justification_none`・`Argued.justification_none_of_justifications_nil`
- 検証：`Behavior.Matches`・`UseCase.Matches`・`Artifact.Diff.ExposedAdded`・`Verification.trusted`・`Verification.trusted_of_exposedAdded`・`Verification.mem_trusted`・`Verification`・`Verification.behaviorJustifications`・`Verification.uncovered`
- 定理：`Coverage.holds_of_justification_none`・`Coverage.justification_none_of_justifications_nil`・`Verification.behaviors_realized`・`Verification.requirements_hold`・`Verification.realizes_of_uncovered_nil`・`Verification.useCases_realized`・`Verification.needs_useCaseRealized`・`Verification.exposedAdded_realized`

## 振る舞いとユースケースの段

| 対象 | 確かめ方 | 段 | 確かめないとき |
| --- | --- | --- | --- |
| 振る舞いの組み合わせ | 一回当てた照合（y = f1 x）でも、畳み込んだ照合（y = f1 (f2 x)）でもよい | 逸脱＋理由 | 理由を持てば出荷できる |
| 加えた外から見える振る舞いの組み合わせ | 自動の証拠を使わず、実動作の証拠だけで照合する | 逸脱＋理由 | 理由を持てば出荷できる。理由は承認者が読む |
| ユースケース | 畳み込みの照合 | 条件 | 出荷できない |

- ユースケースは[要求](../Need/need.md)であり、満たさなければシステムは出荷できない。振る舞いは、要求を実現する手段の側にある。
- 振る舞いの一部を理由つきで確かめずにおくと、f2 も f1 も確かめた組み合わせでは期待値どおりなのに、f2 x が f1 の確かめていない組み合わせに落ちることがある。このとき、使い方の道筋は確かめられていない。ユースケースを畳み込みの照合で必ず確かめるのは、このためでもある。
- ユースケースを一回照合すると、その道筋で通った振る舞いの組み合わせの証拠にもなる。

## 外から見える振る舞いは自動の証拠に任せない

外から見える振る舞いの変化は、本番に出ると、利用者の操作やデータが残るので戻せない（[割り方](../Split/split.md)の外の巻き込み）。自動の証拠は、期待値をどう書いたかまでしか確かめないので、期待値の書き違いは、自動の証拠では見つからない。そこで、変更前になく変更後にある外から見える振る舞い（`Artifact.Diff.ExposedAdded`）の組み合わせは、自動の証拠が含んでいても、人が実動作で確かめる。

| 振る舞い | 確かめたで使ってよい自動の証拠（`Verification.trusted`） |
| --- | --- |
| 加えた外から見える振る舞い | なし。実動作の証拠だけ |
| それ以外 | 自動の証拠をすべて |

そのため、加えた外から見える振る舞いは、確かめない組み合わせがなければ、自動の証拠が観測されたことを前提にせずに実現されている（`Verification.exposedAdded_realized`）。確かめない理由を持てるのは、ほかの組み合わせと同じ（逸脱の段）で、その理由は確かめない部分（`Verification.uncovered`）として承認者が読む。この確かめは、割り方では人が確かめる費用に数える（`Task.checkCost`）。

## ほかとのつながり

- 組み合わせは、状態の因子と引数の因子の水準を掛け合わせ、前提を満たすものを残した一覧（`Behavior.cases`）から取る。一覧には前提を満たすどの組み合わせもあるので、一覧をすべて確かめれば、振る舞いは実現されている。組み合わせが多すぎて確かめないものは、理由を持つ。初期状態から着けない状態は、理由を書かずに、前提の外に出せる（[ユースケース](../UseCase/use-case.md)）。
- 同じ証拠（e2e テストなど）を、いくつもの組み合わせの確かめたで使ってよい（[Issue](../Issue/issue.md) の「二つの検証」）。CI のように自動で確かめられた証拠は、加えた外から見える振る舞いのほかでは、書き写さずに使える。
- 確かめない組み合わせも示さない要件もなければ、要件が成り立つ（`Verification.requirements_hold`）。これが要件の充足の根拠になる（[要件](../Requirement/requirement.md)）。要求の実現は、ユースケースの畳み込みの照合が根拠になり、確かめない理由の有無によらず検証から言える（[ユースケース](../UseCase/use-case.md)）。
- 確かめない部分の理由は、PR の逸脱として承認の費用に加わる（[PR](../PullRequest/pull-request.md) の「既定路線と逸脱」）。

## まだ決めていないこと

- 変える振る舞いのうち、変える前だけが外から見え、変えた後は外から見えないもの（`Behavior.Change.Exposed` の `modify` で古い側だけが外から見える）は、外の巻き込みには数えるが、人が実動作で確かめる対象には入れない。外から観測できない振る舞いは、外から実動作で確かめられないため。外から見えなくなったことを人がどう確かめるかは、まだ決めていない。
