---
type: concept
title: 要件
description: 成果物が満たすべき条件。下の要件に分けられ、分けた要件はすべてのかつ。Issue で提案され、PR で取り込まれると成果物の要件になり、一部はリジェクトされる。リポジトリは、取り込まれた要件の集積である。
tags: [development, requirement]
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-29T00:00:00Z" }
---

# 要件

要件（`Requirement`）は、成果物が満たすべき条件。上の要件（「使いやすくする」など）は、下に分けていくと、どこかで葉の命題に行き着く。

## Lean で読むもの

- `Model.lean`：`Proposition`・`Proposition.Formal`・`Proposition.words`・`Requirement.Body`・`Requirement.Body.atoms`・`Requirement.Basis`・`Requirement`・`Requirement.atoms`・`Requirement.Basis.Within`・`Requirement.Grounded`
- `Genre.lean`：`Requirement.Reader.Question.done`・`Requirement.Move.requirements`
- [成果物](../Artifact/artifact.md)の `Spec.lean`：`Artifact.Spec.Derived`
- [成果物](../Artifact/artifact.md)の `Correctness.lean`：`Proposition.Holds`・`Requirement.Holds`

## 要件の状態と置き場所

要件の形は、どの状態でも同じ。置き場所が状態によって変わる。

| 状態 | 置き場所 | 意味 |
| --- | --- | --- |
| 提案された | [Issue](../Issue/issue.md) の中 | まだ求めている段階 |
| 取り込まれた | [成果物](../Artifact/artifact.md)の中 | PR が承認されて、成果物の要件になった |
| リジェクトされた | どこにも残らない | 提案されたが、取り込まれなかった |

- Issue の提案された要件は、[PR](../PullRequest/pull-request.md) によって、取り込まれた要件に変わる。一部は、PR が引き受けなかったり、承認されなかったりして、リジェクトされる。
- [リポジトリ](../Repository/repository.md)は、承認された PR の履歴なので、取り込まれた要件の集積である。ただし、今の要件を知るのに履歴をさかのぼる必要はない。取り込まれた要件は、断面のドキュメントで読める（`Artifact.SpecInGenres`、[成果物](../Artifact/artifact.md)）。
- どの葉も形式的に検証できる Issue が、詰め終わった Issue（`Issue.Refined`）である。成り立つことは観測できないので、[検証](../Verification/verification.md)で確かめた振る舞いから論証で導く（`Requirement.ArguedFrom`）。
- 要件は、[振る舞い](../Behavior/behavior.md)か[制約](../Constraint/constraint.md)から来て、その出どころを指す（`Artifact.Spec.Derived`）。
- 振る舞いから来る要件は、その振る舞いの言葉で書く。

## 要件の分け方

- 要件を、機能要件と非機能要件に分けない。ふつう非機能要件と呼ばれるもののうち、ある振る舞いの質（応答の速さなど）は、その振る舞いから来る要件になる。どの振る舞いにもかかる選べない条件は制約になり、そこから来る要件は制約のドキュメントに書く。ソースの書き方の決まり（保守のしやすさなど）は設計ルールになる。
