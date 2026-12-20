---
type: concept
title: 地図
description: ディレクトリとファイルの名前の木。どの節も、その下のファイルの集まり（区域）を指す。名前が一段下を要約し、どのファイルも下りる途中で見た兄弟の表だけを使うとき、よく地図になっていて、探す費用と理解する費用が下がる。
tags:
  - information-architecture
  - map
  - structure
sources:
  - resource: ./Model.lean
  - resource: ./Shape.lean
  - resource: ./Search.lean
  - resource: ./Zone.lean
  - resource: ./Uses.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-06T00:00:00Z"
---

# 地図

人が読むものは、[ブロックの木](../Block/block.md)だけではない。ディレクトリとファイルも、名前の木をなしている。これを地図（`Map`）と呼ぶ。地図の葉はファイルで、ファイルの中はブロックの木が受け持つ。

## ブロックの木との比べ方

|                    | ブロックの木               | 地図                             |
| ------------------ | -------------------------- | -------------------------------- |
| 何が見えるか       | 読んだ分だけ見える         | 何も開かずに全体が見える         |
| 節が持つもの       | 見出しと中身と、読ませるか | 名前だけ                         |
| 区域として指せるか | 汎用の道具では指せない     | どの節も、パスとして区域を指せる |
| 効き目を測る費用   | 読む費用（通読）           | 探す費用（一本の枝だけを下る）   |

ブロックの木の読む費用は通読の費用で、中身のないディレクトリを載せると下を全部読むことになり、地図の価値が式に出てこない。そのため、地図には探す費用を別に置く。

## ファイルの入口、作業領域、依存先をたどる

- 地図の形はファイルの種類によらない。ファイルが何であるかは、使う側が決める。どのファイルを節の表（入口）とするかも使う側が決めるが、中身を開かずに見つけられるよう、フォルダ名とファイル名で決める。[成果物](../../Development/Artifact/artifact.md)では、葉は置き場所（`Place`）で、表は `index.md`（OKF の仕様）と、フォルダの `Model.lean` と、フォルダ名をケバブケースにした説明の md（このリポジトリの決まり、`Place.face`、[構造](../../Development/Artifact/artifact.md)）である。
- 節の並びとしての区域（`Map.Zone`）は、触れてよい場所を渡すのに使う（[Task](../../Development/Task/task.md)・[Issue](../../Development/Issue/issue.md)）。
- 名前の言うことに当たるものがすべてその区域にあること（`Map.Exhaustive`）は、事実をどこに置くかの問題で、SSoT の側（[SSoT](../../Development/Artifact/artifact.md)）に預け、ここでは仮定として置く。外部の振る舞いを兄弟で説明できること（`Map.UsesSeen`）とは、問うものが違う。

|                  | 問うこと                               | 見落とさないもの         |
| ---------------- | -------------------------------------- | ------------------------ |
| `Map.Exhaustive` | 名前の言う事実が、どこに置かれているか | 名前で探しているもの     |
| `Map.UsesSeen`   | 置き場所が、どこを使っているか         | 節を理解するのに要るもの |

## Lean で読むもの

- `Shape.lean`：`Map`・`Map.name`・`Map.children`・`Map.files`・`Map.nodes`・`Map.child?`・`Map.select`
- `Zone.lean`：`Map.leaves`・`Map.Zone`・`Map.Zone.Contains`・`Map.Zone.files`・`Map.Zone.outsideFiles`・`Map.Zone.SameOutside`・`Map.Zone.Sub`・`Map.Zone.Overlaps`・`Map.Zone.whole`
- `Search.lean`：`Map.Searcher`・`Map.Searcher.narrowCost`・`Map.Searcher.zoneCost`・`Map.Summarizes`・`Map.Searcher.searchCost`・`Map.Along`
- `Uses.lean`：`Map.seen`・`Map.face`・`Map.seenFaces`・`Map.UsesSeen`・`Map.Searcher.findCost`・`Map.Searcher.understandCost`
- `Model.lean`：`Map.WellMapped`・`Map.Everywhere`・`Map.Says`・`Map.Exhaustive`
