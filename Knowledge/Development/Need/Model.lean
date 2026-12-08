import Knowledge.Documentation.Model

/-! # 要求のモデル

要求は、「〈アクター〉が〈何か〉する」（ユースケース）を、制約を満たす形で実現する。要件は、要求を、満たされたかを判断できる条件に詰めたもので、
要求一つから、要件がいくつも導かれる。要求を求める行為（Issue）は履歴に溶けるが、要求の中身は断面に残る。 -/

namespace Knowledge.Development

/-- アクター。成果物を使って何かをする者（人や、別のシステム）。 -/
opaque Actor : Type

/-- 行い。アクターがすること。 -/
opaque Act : Type

/-- 要求。アクター `actor` が `act` する（ユースケース）を、制約を満たす形で実現する。要件と違い、成り立つかではなく、実現したかを問う（`Need.Realized`）。
制約は、特定の要求に付かず断面に独立してあるので、要求は制約を持たない。 -/
structure Need where
  actor : Actor  -- 誰が
  act : Act      -- 何をする

/-- 要求を言い表す語（アクターと行いの語）。要件を書く「要求の言葉」は、この語である（`Artifact.SpeaksNeeds`）。 -/
opaque Need.words : Need → List Documentation.Word

end Knowledge.Development
