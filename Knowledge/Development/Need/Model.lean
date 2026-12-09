import Knowledge.Documentation.Model
import Knowledge.Development.UseCase.Model

/-! # 要求のモデル

要求は、「〈アクター〉が〈何か〉する」を、制約を満たす形で実現する。〈何か〉は目的で、ユースケース（使い方）で実現される。
ユースケースは、始まりの状態に振る舞いを畳み込んでいく使い方である。要件は、要求を、満たされたかを判断できる条件に詰めたもので、
要求一つから、要件がいくつも導かれる。要求を求める行為（Issue）は履歴に溶けるが、要求の中身は断面に残る。 -/

namespace Knowledge.Development

/-- アクター。成果物を使って何かをする者（人や、別のシステム）。 -/
opaque Actor : Type

/-- 目的。アクターが成果物を使って達すること（「ログインする」など）。一つの操作ではなく、操作の列が着く先である。 -/
opaque Goal : Type

/-- アクターを、因子の水準として見たもの。 -/
noncomputable opaque Actor.level : Actor → Level

/-- 要求。アクター `actor` が `goal` する、を制約を満たす形で実現する。要件と違い、成り立つかではなく、実現したかを問う（`Need.Realized`）。
制約は、特定の要求に付かず断面に独立してあるので、要求は制約を持たない。
目的は、ユースケース（主な流れと、それ以外の流れ）で実現される。ユースケースは、使い方として、始まりの状態に振る舞いを畳み込む。 -/
structure Need where
  actor : Actor                -- 誰が
  goal : Goal                  -- 何をする（目的）
  useCases : List UseCase      -- 目的を実現するユースケース
  actor_factor : ∀ u ∈ useCases, ∃ f ∈ u.factors, actor.level ∈ f.levels  -- どのユースケースでも、因子の一つが、アクターを水準に持つ

/-- 要求を言い表す語（アクターと目的の語）。要件を書く「要求の言葉」は、この語である（`Artifact.SpeaksNeeds`）。 -/
opaque Need.words : Need → List Documentation.Word

end Knowledge.Development
