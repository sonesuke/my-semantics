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
目的は、ユースケース（主な流れと、それ以外の流れ）で実現される。どのユースケースも、主体がアクターの一員である（起点）。
アクターの一員を表す水準を持つ因子は求めない。一員が因子の水準に表されるのは、システムがそれが誰かを知り、それで振る舞いが変わるときに限る（`Actor.Known`）。
主体と、因子の水準が表す一員が一致することも求めない（管理者の alice が bob を止める）。
主体のほかに、操作の対象として語られるアクター（止められる利用者など）を持てる（終点）。 -/
structure Need where
  actor : Actor                -- 誰が（主体のアクター）
  goal : Goal                  -- 何をする（目的）
  useCases : List UseCase      -- 目的を実現するユースケース
  objects : List Actor         -- 操作の対象として語られるアクター
  subject_actor : ∀ u ∈ useCases, u.subject ∈ actor.members  -- どのユースケースも、主体がアクターの一員

/-- 要求を言い表す語（アクターと目的の語）。要件を書く「要求の言葉」は、この語である（`Artifact.SpeaksNeeds`）。 -/
opaque Need.words : Need → List Documentation.Word

/-! ## ユースケースのドキュメント

仕様のドキュメントの種類のうち、ユースケースのドキュメント。文書の知識（Documentation）を、要求に当てはめる。
要求と、そのユースケースと、それから導かれた要件は、同じユースケースのドキュメントに書く。ユースケースは振る舞いを畳み込む使い方なので、
ユースケースのドキュメントは、振る舞いを書き写さずに名前で参照し、始まりの状態・振る舞いの列・期待値を書く。
因子と水準の働きは期待される振る舞いのもの（`Behavior.Move.factors`）を、要件の働きは要件のもの（`Requirement.Move.requirements`）を使う。 -/

section
open Knowledge.Documentation

/-- 何をするのか（要求の目的） -/
def Need.Reader.Question.act : Topic := ⟨"何をするのか"⟩

/-- どの状態から、どの振る舞いを順に動かすと、どの状態に着くのか（ユースケースの始まりの状態・振る舞いの列・期待値） -/
def Need.Reader.Question.flow : Topic := ⟨"どの状態から、どの振る舞いを順に動かすと、どの状態に着くのか"⟩

/-- ユースケース。〈アクター〉が〈何か〉する、を示す（要求。〈何か〉は目的）。 -/
def Need.Move.useCase : Move where
  name := "ユースケース"
  answers t := t = Need.Reader.Question.act
  style s := s.diction.Concrete

/-- 流れ。ユースケースごとに、始まりの状態と、振る舞いの列と、期待値（終わりの状態）を、表で示す。
振る舞いは名前で参照し、その期待値を書き写さない。 -/
def Need.Move.flow : Move where
  name := "流れ"
  answers t := t = Need.Reader.Question.flow
  style s := s.format.Tabular ∧ s.diction.Concrete

/-- ユースケースのドキュメントの種類。要求のあとに、因子と水準と流れを置き、最後に要件を置く。
Issue と PR と同じく、節をまたいで同じ語を使い、言い直さない。 -/
def Need.genre : Genre :=
  ⟨[Need.Move.useCase, Behavior.Move.factors, Need.Move.flow, Requirement.Move.requirements],
    fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩

/-- 検算。ユースケースのドキュメントは、ユースケース・因子と水準・流れ・要件をこの順に持つ。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["ユースケース", "因子と水準", "流れ", "要件"]) :
    (⟨Need.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Need.genre, h]; decide

/-- 検算。期待値の節を置いたユースケースのドキュメントは、種類に従わない（振る舞いの期待値を書き写さず、流れで名前を参照する）。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["ユースケース", "因子と水準", "期待値", "要件"]) :
    ¬(⟨Need.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Need.genre, h]; decide

/-- 検算。要件だけのユースケースのドキュメントは、種類に従わない（要件は、導いた要求と並べて書く）。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["要件"]) :
    ¬(⟨Need.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Need.genre, h]; decide

end

end Knowledge.Development
