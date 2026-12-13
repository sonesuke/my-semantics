import Knowledge.Development.Requirement.Model
import Knowledge.Documentation.Model
import Knowledge.Development.Actor.Model
import Knowledge.Development.UseCase.Model

/-! # 要求のモデル

要求は、「〈アクター〉が〈何か〉する」を、制約を満たす形で実現する。〈何か〉は目的で、ユースケース（使い方）で実現される。
ユースケースは、始まりの状態に振る舞いを畳み込んでいく使い方である。要件は、要求を、満たされたかを判断できる条件に詰めたもので、
要求一つから、要件がいくつも導かれる。要求を求める行為（Issue）は履歴に溶けるが、要求の中身は断面に残る。 -/

namespace Knowledge.Development

/-- 目的。アクターが成果物を使って達すること（「ログインする」など）。一つの操作ではなく、操作の列が着く先である。 -/
opaque Goal : Type

/-- 要求。アクター `actor` が `goal` する、を制約を満たす形で実現する。要件と違い、成り立つかではなく、実現したかを問う（`Need.Realized`）。
制約は、特定の要求に付かず断面に独立してあるので、要求は制約を持たない。
目的は、ユースケース（主な流れと、それ以外の流れ）で実現される。どのユースケースも、主体がアクターの値である（起点）。
アクターの値を表す水準を持つ因子は求めない。値が因子の水準に表されるのは、システムがそれが誰かを知り、それで振る舞いが変わるときに限る（`Actor.Known`）。
主体と、因子の水準が表す値が一致することも求めない（管理者の alice が bob を止める）。
主体のほかに、操作の対象として語られるアクター（止められる利用者など）を持てる（終点）。 -/
structure Need where
  actor : Actor                -- 誰が（主体のアクター）
  goal : Goal                  -- 何をする（目的）
  useCases : List UseCase      -- 目的を実現するユースケース
  objects : List Actor         -- 操作の対象として語られるアクター
  subject_actor : ∀ u ∈ useCases, u.subject.actor = actor  -- どのユースケースも、主体がアクターの値

/-- 要求を言い表す語（アクターと目的の語）。要件を書く「要求の言葉」は、この語である（`Artifact.SpeaksNeeds`）。 -/
opaque Need.words : Need → List Documentation.Word

end Knowledge.Development
