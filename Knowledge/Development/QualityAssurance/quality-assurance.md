---
type: concept
title: 検査設計
description: 仕様を変えたときに、どの検査を見直せばよいかを対の文書からたどる。
tags:
  - development
  - quality-assurance
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
  - resource: ../Artifact/Spec.lean
  - resource: ../Repository/Model.lean
  - resource: ../Issue/Genre.lean
generated:
  by: anthropic/claude-opus-5-5
  at: "2026-12-20T08:01:55Z"
---

# 検査設計

## validate に出力形式を足すとき

[振る舞い](../Behavior/behavior.md)の期待値の表に、出力形式の水準として `json` を足したとする。対の検査設計で「機械向け」と言い直すと、どの行を受け持つかを読むたびに対応を推測することになる。`json` のまま、次のように分担する。

- 文書の中身だけで決まる診断は、core の自動テストで確かめる。
- `--format json` を渡したときの終了コードは、CLI を起動する自動テストで確かめる。
- パイプの先から JSON がどう見えるかは、人が実際に出力を受け取って確かめる。

一つの行を複数の項目から読めることもある。逆に、どの項目にも現れない行があれば「覆わない部分」で理由を探す。分担に漏れがなくても、core のテストだけで終了コードまで確かめられるかは「判断」を読んで人が決める。

## 人が確かめる項目は何と照らすか

上の例でパイプの先の見え方を人が確かめるのも、core や CLI の自動テストと同じく、振る舞いの期待値と照らしている。手段が人でも照らす相手は仕様のままで、人の項目を [PR の検証](../Verification/verification.md)から外してリリース前に実施するのは、PR ごとに繰り返すと人の費用がかさむからである。

意図や目的に合うかは、仕様と照らす項目では確かめない。それは[妥当性確認](../Validation/validation.md)の側の問いで、品質保証では次のペルソナの試行の項目として実施する。

## 操作をまたぐときに読む文書

初めて使う人が診断を頼りに文書を直せるかを知りたいなら、[ユースケース](../UseCase/use-case.md)の対を開く。[ペルソナ](../Persona/persona.md)に正解の操作列まで教えると、目的から操作を選べるかが分からなくなる。一方、診断に機密情報を含めてはならないという外からの条件をたどる入口は、[制約](../Constraint/constraint.md)の対にある。

## 失敗した項目から修正を依頼するまで

たとえば、上限ちょうどの入力が拒まれたとする。仕様どおりの入力を実装が拒めば振る舞いを、上限の読み違いで期待値を決めていれば検査設計を、テストが一つ大きい値を送っていればテストを直す。修正を子に依頼しても、どの版で何を見つけたかは元の [Issue](../Issue/issue.md) に残る。

別の版で同じ項目を読み直すときは、[リポジトリ](../Repository/repository.md)の記録から、前の結果を使った理由と元の合否をたどる。理由が十分かは、出す版を判断するときの問いになる。

## Lean で読むもの

- `Model.lean`：`TestDesign.Target`・`TestDesign.Target.Case`・`TestDesign.Method`・`TestDesign.Item`・`TestDesign.Item.Covers`・`TestDesign`・`TestDesign.Covers`
- `Genre.lean`：`TestDesign.Move.target`・`TestDesign.Move.items`・`TestDesign.Move.omissions`・`TestDesign.Move.judgment`・`TestDesign.genre`・`TestDesign.Target.item`・`TestDesign.RefersTo`・`TestDesign.StatedIn`・`Artifact.DesignPair`・`TestDesign.Subject`・`Artifact.DesignsPaired`
- [成果物](../Artifact/artifact.md)の `Spec.lean`：`Artifact.Spec.targets`・`Artifact.Spec.Covered`
- [リポジトリ](../Repository/repository.md)の `Model.lean`：`Repository.Run`・`Repository.Recorded`・`Repository.Defect`
- [Issue](../Issue/issue.md)の `Genre.lean`：`Issue.qaGenre`
