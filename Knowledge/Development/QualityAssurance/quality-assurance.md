---
type: concept
title: 検査設計
description: 仕様を変えたときに、どの検査を見直せばよいかを対の文書からたどる。組み合わせごとに、範囲と実行者の順位で一番上の手段を選び、一度だけ確かめる。下りるときと重ねるときは理由を残す。要件は検査の対象にせず、出どころの組と制約を覆って論証で確かめ、確かめられないまま残るのは理由を添えた観測できない要件だけにする。
tags:
  - development
  - quality-assurance
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
  - resource: ./Requirement.lean
  - resource: ../Verification/Model.lean
  - resource: ../Behavior/Model.lean
  - resource: ../Artifact/Spec.lean
  - resource: ../Repository/Model.lean
  - resource: ../Issue/Genre.lean
generated:
  by: openai/gpt-6.3-astra
  at: "2026-12-21T12:44:22Z"
---

# 検査設計

## validate に出力形式を足すとき

[振る舞い](../Behavior/behavior.md)の期待値の表に、出力形式の水準として `json` を足したとする。対の検査設計で「機械向け」と言い直すと、どの行を受け持つかを読むたびに対応を推測することになる。`json` のまま、組み合わせごとに手段を選ぶ。

手段は範囲（e2e・unit）と実行者（CI・AI・人）の組で、その並びは `TestDesign.Method.ranking` にある。

- 文書の中身で決まる診断も、`--format json` を渡したときの終了コードも、CLI を起動して出力を照らす CI の e2e が届くので、それで確かめる。一番上の手段なので、下りた理由はいらない。
- 同じ診断を core の単体テストでも確かめると、同じ組み合わせを下の手段で重ねることになる（`TestDesign.CheckedOnce`）。重ねた理由を書けば、検査設計に数えてよい。ただし core の単体テストは一番上より下の手段なので、重ねた理由とは別に、下りた理由と部品からの論証も要る（`TestDesign.Ranked`）。理由を書けないなら、core の単体テストは開発者の道具として残し、検査設計には数えない。
- 端末に出したときの色や折り返しのように CI で観測を再現できない組み合わせは、AI の e2e に下りて、下りた理由を残す（`TestDesign.Ranked`）。AI にも動かせない操作だけを人の e2e で確かめる。
- 読み込みの途中で文書が消えたときのように外から届かない組み合わせは、e2e が届かないので CI の unit に下りて確かめる。そのときは、部品の結果からなぜ振る舞いが成り立つと言えるかの論証を理由に持つ。
- 読み込みの途中で失敗したときに、文書の中の秘密の値を診断にそのまま書き出す組み合わせのように取り返しのつかないものは、外から届かなくても、まず e2e で確かめる手を探す（`TestDesign.IrreversibleAtE2e`）。unit に下ろすなら、同じ下りた理由に、部品からの論証に加えて、振る舞いを観測しないまま出してよい根拠を書く。論証を誤ったまま出せば戻せないので、部品からの論証だけでは下ろせない。e2e で確かめられず、その根拠も書けなければ、「覆わない部分」に理由を書く。CI の e2e で確かめたうえで、出したあとでは戻せないことを理由に人の e2e でも重ねて確かめてよい。人の e2e は CI の e2e より下の手段なので、重ねた理由とは別に下りた理由も要る（`TestDesign.Ranked`）。

どの項目にも現れない行があれば、「覆わない部分」で理由を探す。CI の e2e より下の手段で確かめている行や、いくつもの項目で重ねて確かめている行があれば、下りた理由や重ねた理由が十分かを「判断」で読んで人が決める。取り返しのつかない行を unit で確かめていれば、下りた理由が、観測せずに出してよい根拠まで論じているかも読む。

## 無権限の削除をどこで確かめるか

[削除](../Behavior/behavior.md)の検査を、権限があれば削除する項目と、権限がなければ拒否し、記事が残り、表示だけが変わることを確かめる項目に分ける。受理の項目だけを何度実施しても、試せる拒否の組は覆えない。

- 試せる組を検査設計から省くなら、組ごとに `TestDesign.omission` に理由を残す。その組を要件の根拠として覆ったことにはならない。
- 変えた振る舞いの CI・AI の項目を PR で確かめないなら、項目の理由が[検証](../Verification/verification.md)の `Verification.uncovered` に入る。人の項目は品質保証で実施する。

## 人が実行する項目は何と照らすか

上の例で人が確かめる項目も、CI や AI の e2e と同じく、振る舞いの期待値と照らしている。手段が人でも照らす相手は仕様のままで、人の項目が [PR の検証](../Verification/verification.md)から外れるのは、照らす相手ではなく実行者の違いによる。

意図や目的に合うかは、仕様と照らす項目では確かめない。それは[妥当性確認](../Validation/validation.md)の側の問いで、品質保証では次のペルソナの試行の項目として実施する。

## 操作をまたぐときに読む文書

初めて使う人が診断を頼りに文書を直せるかを知りたいなら、[ユースケース](../UseCase/use-case.md)の対を開く。[ペルソナ](../Persona/persona.md)に正解の操作列まで教えると、目的から操作を選べるかが分からなくなる。一方、診断に機密情報を含めてはならないという外からの条件をたどる入口は、[制約](../Constraint/constraint.md)の対にある。

## 要件ごとの表を持たない

[要件](../Requirement/requirement.md)は検査の対象ではない。要件が品質保証で確かめられるかは、断面にある出どころの振る舞いの組と制約を検査項目が覆い、そこから論証が立つかで決まる（`Requirement.Assured`）。そのため、検査設計の文書に要件ごとの表を置かない。文書に要件が出てくるのは、観測できない理由を添えた要件だけである（`Artifact.DesignPair`）。

確かめられない要件が見つかったら、まず観測できるかを考える。

- 「`--format json` の出力は JSON として読める」は観測できる。確かめられないなら、出力形式 `json` の行の期待値が出力を書ききっていないか、その行を検査設計が覆っていないかのどちらかで、品質保証の不備になる（`Artifact.ObservableAssured`）。直すのは振る舞いの期待値か検査設計で、要件を直接確かめるテストを足すことではない。根拠の行を「覆わない部分」に理由つきで省いても通らない。
- 「診断に文書の中の秘密の値を書き出さない」は、ある行為をしないことなので、どれだけ観測しても確かめきれない。出どころの振る舞いの検査設計に、観測以外の根拠（秘密の値を診断に渡す経路がコードにないことなど）を理由として添える（`Artifact.UnobservableJustified`）。その理由で出してよいかは、[デプロイの承認者](../DeployApprover/deploy-approver.md)が出す断面を判断するときに認める。

## 失敗した項目から修正を依頼するまで

たとえば、上限ちょうどの入力が拒まれたとする。仕様どおりの入力を実装が拒めば振る舞いを、上限の読み違いで期待値を決めていれば検査設計を、テストが一つ大きい値を送っていればテストを直す。修正を子に依頼しても、どの版で何を見つけたかは元の [Issue](../Issue/issue.md) に残る。

別の版で同じ項目を読み直すときは、[リポジトリ](../Repository/repository.md)の記録から、前の結果を使った理由と元の合否をたどる。理由が十分かは、出す版を判断するときの問いになる。

## まだ決めていないこと

- どの要件が観測できるかを機械的に決めること（範囲の外）。人が判定し、観測できない理由の妥当さはデプロイの承認者が判断する。
- 観測できない要件を制約に移すか、範囲を閉じて観測できる要件に言い直すかの選び方（範囲の外）。

## Lean で読むもの

- `Model.lean`：`Requirement.Observable`・`TestDesign.Target`・`TestDesign.Target.Case`・`TestDesign.Scope`・`TestDesign.Scope.gap`・`TestDesign.Runner`・`TestDesign.Runner.cost`・`TestDesign.Method`・`TestDesign.Method.scope`・`TestDesign.Method.runner`・`TestDesign.Method.e2e`・`TestDesign.Method.unit`・`TestDesign.Method.NoLower`・`TestDesign.Item`・`TestDesign.Item.Covers`・`TestDesign.Item.Checks`・`TestDesign`・`TestDesign.Covers`・`TestDesign.Target.Reaches`・`TestDesign.Target.PartsArgument`・`TestDesign.Target.Irreversible`・`TestDesign.Target.IrreversibleArgument`・`TestDesign.Target.Highest`・`TestDesign.Ranked`・`TestDesign.Item.Overlaps`・`TestDesign.CheckedOnce`・`TestDesign.IrreversibleAtE2e`
- `Genre.lean`：`TestDesign.Move.target`・`TestDesign.Move.items`・`TestDesign.Move.omissions`・`TestDesign.Move.judgment`・`TestDesign.genre`・`TestDesign.Target.item`・`TestDesign.RefersTo`・`TestDesign.StatedIn`・`TestDesign.Mentions`・`Artifact.DesignPair`・`TestDesign.Subject`・`Artifact.DesignsPaired`
- `Requirement.lean`：`Requirement.Basis.target`・`Requirement.GroundsCovered`・`Requirement.Assured`・`Artifact.ObservableAssured`・`TestDesign.TargetsBasis`・`Artifact.UnobservableJustified`
- [検証](../Verification/verification.md)の `Model.lean`：`Behavior.attempts`・`TestDesign.Item.Matches`・`Verification.uncovered`・`Requirement.Basis.HoldsIn`・`Requirement.ArguedFrom`
- [成果物](../Artifact/artifact.md)の `Spec.lean`：`Artifact.Spec.targets`・`Artifact.Spec.Covered`
- [リポジトリ](../Repository/repository.md)の `Model.lean`：`Repository.Run`・`Repository.Recorded`・`Repository.Defect`
- [Issue](../Issue/issue.md)の `Genre.lean`：`Issue.qaGenre`
- [振る舞い](../Behavior/behavior.md)の `Model.lean`：`Behavior.Attempt`
