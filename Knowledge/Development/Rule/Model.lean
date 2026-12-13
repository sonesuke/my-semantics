import Knowledge.Development.Requirement.Model
import Knowledge.Development.Constraint.Model
import Knowledge.Development.Source.Model

/-! # 設計ルールのモデル

設計ルールは、ソースが従う決まり。要件と制約から決まる。 -/

namespace Knowledge.Development

/-- 設計ルール。ソースが従う決まり。要件でも振る舞いでもない。
ルールは各ソースの書き方（コードとコメント）についての決まりなので、振る舞いと違いソース一つずつを相手にする。 -/
structure Rule where
  ConformedBy : Source → Prop  -- ソース一つがルールに適合する

/-- 設計ルールの出どころ。設計ルールは、要件か制約から決まる。 -/
inductive Rule.Basis where
  | requirement (r : Requirement)  -- 要件
  | constraint (c : Constraint)    -- 制約

end Knowledge.Development
