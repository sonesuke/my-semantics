---
type: concept
title: ブロックの木
description: 人が読むもの（ドキュメントもソースも）の共通の形。ブロックは見出しと中身と下のブロックの並びを持ち、中身を読ませるかを、文章の形に表れた設計意図として持つ。
tags: [information-architecture, block, structure]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-06T00:00:00Z" }
---

# ブロックの木

ドキュメントもソースも、人が読むものであり、ブロックの木（`Block`）である。よく構造化されていることと読む費用を、ドキュメントとソースで一度だけ定めるため、共通の形としてここに置く。何も開かずに全体が見える名前の木（ディレクトリとファイル）は、別の概念の[地図](../Map/map.md)で、ブロックの木とはファイルでつながる。

## Lean で読むもの

`Model.lean` に、次の順で置いている。

- リストの和：`sum_map_le`・`le_sum_of_mem`（ブロックの木の読む費用と、地図の探す費用の両方が使う）
- 形：`Block.Intent`・`Block`・`Block.flatten`
- 要約と読む費用：`Block.Condenses`・`Block.Summarizes`・`Block.Stops`・`Block.cost`・`Block.cost_eq`・`Block.heading_le_cost`・`Block.cost_of_stops`・`Block.cost_of_not_stops`・`Block.cost_mono`
- よく構造化されたブロック：`Block.WellStructured`・`Block.Everywhere`・`Block.wellStructured_of_read`・`Block.Everywhere.imp`・`Block.WellStructured.stops`・`Block.cost_of_wellStructured`

## ほかとのつながり

- 見出しと中身が何であるか、読ませるかをどう決めるかは、人が読むものの種類が決める。[文書](../../Documentation/Document/document.md)の節は見出しが文字列で中身が本文、[ソース](../../Development/Artifact/artifact.md)は見出しが宣言の形と名前と型と docstring で中身が本文のコードとコメントである。成果物では、ソースは宣言の形で、ドキュメント（md）は「見出しは読ませる」という書式の決まりで、読ませるかを決める。
- 読む費用を当てはめたものが、文書の読者の費用（`Reader.blockCost`、[読者](../../Documentation/Reader/reader.md)）と、開発者がソースを読む費用（`Developer.blockCost`、[開発者](../../Development/Developer/developer.md)）である。読む人が見出しから中身をつかめるかは、読む人の費用（語彙など、[情報伝達](../../Documentation/documentation.md)）が扱う。
- 読ませるブロックの見出しが中身の問いを示しているかは、ここでは問わない。文書では、種類に従うこと（`Document.Placed` など）が見る。
- 名前を見て範囲を絞れるかを問う、よく地図になっていること（[地図](../Map/map.md)）は、似た形の別の性質で、探す費用の差として表れる。
- 成果物の性質としては、[成果物](../../Development/Artifact/artifact.md)の `Artifact.WellStructured` に置く。

## まだ扱っていないこと

目的によって、読ませないブロックの中身まで読む人の費用は扱わない。
