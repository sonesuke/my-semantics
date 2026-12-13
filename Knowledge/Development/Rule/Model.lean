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

/-- ルールの中身。設計ルールはソースコードが守り、運用ルールは運用オペレーションが守る。
運用ルールは、ドキュメントや IaC として成果物の中に表現される（`Artifact.OperationsExpressed`）。
運用オペレーションが従わないときは、その理由を PR か Issue に書く。実際に従ったかは、監査の話で、ここでは問わない。 -/
inductive Rule.Body where
  | design (conformedBy : Source → Prop)  -- 設計ルール：ソース一つが守るか
  | operation (o : Rule.Operation)        -- 運用ルール

/-- ルール。中身と、出どころの要件と、なぜそのルールにしたかの判断を持つ。出どころは、なくてもよい（判断だけで立つ）。
判断は、今そのルールである理由で、いつ誰が決めたかの経緯ではない（経緯は Issue・PR が持つ）。 -/
structure Rule where
  body : Rule.Body                -- 中身
  basis : List Requirement        -- 出どころの要件
  judgment : Justification        -- 判断

/-- ルールの種類。 -/
inductive Rule.Kind where
  | design     -- 設計ルール
  | operation  -- 運用ルール
  deriving DecidableEq

/-- ルールの種類。 -/
def Rule.kind (r : Rule) : Rule.Kind :=
  match r.body with
  | .design _ => .design
  | .operation _ => .operation

/-- ソース一つがルールを守る。設計ルールで問う。運用ルールはソースが守るものではないので、いつも成り立つとする。 -/
def Rule.ConformedBy (r : Rule) (s : Source) : Prop :=
  match r.body with
  | .design p => p s
  | .operation _ => True

/-- ソース `s` が、ルール `r` を守らない理由。ソース自身に書く（lint の抑制に添える理由など）。書いていなければ none。 -/
opaque Source.exemption : Source → Rule → Option Justification

/-- ルールの出どころが、要件の並び `rs` にある。出どころを持たないルールでも成り立つ（判断だけで立つ）。 -/
def Rule.Grounded (u : Rule) (rs : List Requirement) : Prop :=
  ∀ r ∈ u.basis, r ∈ rs

/-- 制約がルールに落ちている。要件の並び `rs` に、制約 `c` から来る要件があり、ルールの並び `us` に、その要件を出どころに持つルールがある。
外の言葉で書かれた制約が、要件を通して、このリポジトリのルールに落ちている。 -/
def Constraint.RuledBy (c : Constraint) (rs : List Requirement) (us : List Rule) : Prop :=
  ∃ r ∈ rs, Requirement.Basis.constraint c ∈ r.basis ∧ ∃ u ∈ us, r ∈ u.basis

end Knowledge.Development
