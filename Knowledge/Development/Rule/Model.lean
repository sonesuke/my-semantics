import Knowledge.Development.Requirement.Model
import Knowledge.Development.Source.Model

/-! # ルールのモデル

ルールは、成果物が従う決まり。設計ルールと運用ルールがあり、どちらも要件から決まる。 -/

namespace Knowledge.Development

/-- ルールの種類。 -/
inductive Rule.Kind where
  | design     -- 設計ルール：ソースの書き方（コードとコメント）の決まり
  | operation  -- 運用ルール：作業や環境の進め方の決まり（ブランチ保護、レビューの手順など）
  deriving DecidableEq

/-- ルール。成果物が従う決まり。要件でも振る舞いでもない。設計ルールは、ソース一つずつが適合するかを問う。
運用ルールは、ドキュメントや IaC として成果物の中に表現される（`Artifact.OperationsExpressed`）。実際に守られているかは問わない。 -/
structure Rule where
  kind : Rule.Kind              -- 種類
  ConformedBy : Source → Prop   -- ソース一つがルールに適合する（設計ルールで問う）

end Knowledge.Development
