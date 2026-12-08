import Knowledge.Documentation.Model
import Knowledge.Development.Behavior.Model

/-! # 要求のモデル

要求は、「〈アクター〉が〈何か〉する」（ユースケース）を、制約を満たす形で実現する。ユースケースは、期待される振る舞いの一つの型である。要件は、要求を、満たされたかを判断できる条件に詰めたもので、
要求一つから、要件がいくつも導かれる。要求を求める行為（Issue）は履歴に溶けるが、要求の中身は断面に残る。 -/

namespace Knowledge.Development

/-- アクター。成果物を使って何かをする者（人や、別のシステム）。 -/
opaque Actor : Type

/-- 行い。アクターがすること。 -/
opaque Act : Type

/-- アクターを、因子の水準として見たもの。ユースケースの振る舞いでは、誰がするかが因子の一つになる。 -/
noncomputable opaque Actor.level : Actor → Level

/-- 要求。アクター `actor` が `act` する（ユースケース）を、制約を満たす形で実現する。要件と違い、成り立つかではなく、実現したかを問う（`Need.Realized`）。
制約は、特定の要求に付かず断面に独立してあるので、要求は制約を持たない。
ユースケースは、期待される振る舞いとして書く。因子にアクターとそのときの状況を、期待値にアクターがその行いをできることやその結果を持つ。 -/
structure Need where
  actor : Actor        -- 誰が
  act : Act            -- 何をする
  behavior : Behavior  -- ユースケースの期待される振る舞い
  actor_factor : ∃ f ∈ behavior.factors, actor.level ∈ f.levels  -- 因子の一つが、アクターを水準に持つ

/-- 要求を言い表す語（アクターと行いの語）。要件を書く「要求の言葉」は、この語である（`Artifact.SpeaksNeeds`）。 -/
opaque Need.words : Need → List Documentation.Word

end Knowledge.Development
