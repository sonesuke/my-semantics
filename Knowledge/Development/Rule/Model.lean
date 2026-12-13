import Knowledge.Development.Requirement.Model
import Knowledge.Development.Source.Model
import Knowledge.Discipline.Model

/-! # ルールのモデル

ルールは、ソースコードか運用オペレーションが守るべき決まり。絶対ではなく、守らないときは理由を書く（逸脱＋理由の段）。
設計ルールと運用ルールがあり、どちらも要件から決まるか、判断だけで立つ。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification)

/-- 運用ルールの中身（ブランチ保護、レビューの手順など）。 -/
opaque Rule.Operation : Type

/-- ルール。設計ルールはソースコードが守り、運用ルールは運用オペレーションが守る。
運用ルールは、ドキュメントや IaC として成果物の中に表現される（`Artifact.OperationsExpressed`）。
運用オペレーションが従わないときは、その理由を PR か Issue に書く。実際に従ったかは、監査の話で、ここでは問わない。 -/
inductive Rule where
  | design (conformedBy : Source → Prop)  -- 設計ルール：ソース一つが守るか
  | operation (o : Rule.Operation)        -- 運用ルール

/-- ルールの種類。 -/
inductive Rule.Kind where
  | design     -- 設計ルール
  | operation  -- 運用ルール
  deriving DecidableEq

/-- ルールの種類。 -/
def Rule.kind : Rule → Rule.Kind
  | .design _ => .design
  | .operation _ => .operation

/-- ソース一つがルールを守る。設計ルールで問う。運用ルールはソースが守るものではないので、いつも成り立つとする。 -/
def Rule.ConformedBy : Rule → Source → Prop
  | .design p, s => p s
  | .operation _, _ => True

/-- ソース `s` が、ルール `r` を守らない理由。ソース自身に書く（lint の抑制に添える理由など）。書いていなければ none。 -/
opaque Source.exemption : Source → Rule → Option Justification

end Knowledge.Development
