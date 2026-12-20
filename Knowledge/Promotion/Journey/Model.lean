import Knowledge.Promotion.Model
import Knowledge.Development.Validation.Comparison

/-! # ジャーニーと途中で離れる人 -/

namespace Knowledge.Promotion

open Development

/-- 場所の列のつながり。前の場所で着いた段階で次の場所に出会う。 -/
inductive Route : Stage → List Place → Stage → Prop where
  | stop (s) : Route s [] s
  | step (p : Place) {ps s} : Route p.after ps s → Route p.before (p :: ps) s

/-- 列の長さだけ段階が進む。途中で戻ったり同じ段階に留まったりしない。 -/
theorem Route.length {a b ps} (h : Route a ps b) : b.rank = a.rank + ps.length := by
  induction h with
  | stop => simp
  | step p _ ih => rw [ih, p.advances, List.length_cons]; omega

/-- 想定する道筋。主体とその人自身の目的は妥当性確認の試行から取り、別人の結果で補えなくする。
実際に最後まで進むかは別に確かめる。 -/
structure Journey {fs : List Factor} (trial : Persona.Trial fs) where
  places : List Place -- 出会う順
  route : Route .unaware places .achieved -- まだ知らないところから達成まで

/-- 主体が自分の目的のために一歩ずつ進む形。操作と場所は混ぜず、列の要素を引数にする。 -/
structure Scenario (Step : Type) where
  subject : Persona -- 主体
  goal : Goal -- 目的
  owned : goal ∈ subject.goals -- 主体自身の目的
  steps : List Step -- 順にたどる一歩

/-- 操作の列として読む。 -/
def Scenario.ofUseCase (u : UseCase) : Scenario UseCase.Step :=
  ⟨u.subject, u.goal, u.goal_mem, u.steps⟩

variable {fs : List Factor} {t : Persona.Trial fs}

/-- 出会う場所の列として読む。 -/
def Journey.scenario (j : Journey t) : Scenario Place :=
  ⟨t.persona, t.goal, t.owned, j.places⟩

/-- 同じ主体と目的なら、一歩を取り替えても誰の何のためかは変わらない。 -/
theorem Journey.same_subject_goal (j : Journey t) (u : UseCase)
    (hp : u.subject = t.persona) (hg : u.goal = t.goal) :
    (Scenario.ofUseCase u).subject = j.scenario.subject ∧
    (Scenario.ofUseCase u).goal = j.scenario.goal := ⟨hp, hg⟩

/-- 検算。最後までの道筋には四つの場所が要る。 -/
example (j : Journey t) : j.places.length = 4 := by
  simpa [Stage.rank] using j.route.length.symm

/-- 合うとは、習得後に達成できる利用があること。一度の失敗では可能性を否定しない。 -/
def Journey.Fits (_ : Journey t) : Prop := Nonempty t.Use

/-- 実際の終わり。途中で離れた場合はたどった先頭部分だけを、利用した場合は妥当性確認の結果を残す。 -/
inductive Journey.End (j : Journey t) where
  | left (s : Stage) (path : Route .unaware (j.places.take s.rank) s) (early : s.rank < Stage.usingProduct.rank)
  | used (outcome : Validation.Outcome t)

variable {j : Journey t}

/-- 成功の条件。合わない人には利用前の離脱を求め、早さの違いは程度で比べる。 -/
def Journey.End.Success (e : j.End) : Prop :=
  Discipline.Accepts (fun result : j.End => match result with
    | .left .. => ¬j.Fits
    | .used (.success _) => True
    | .used (.failure ..) => False) e

/-- 合う人の成功は目的を達成した記録に限る。 -/
theorem Journey.End.success_iff_of_fits (e : j.End) (h : j.Fits) :
    e.Success ↔ ∃ u : t.Use, e = .used (.success u) := by
  cases e with
  | left => simp [Success, Discipline.Accepts, h]
  | used o => cases o <;> simp [Success, Discipline.Accepts]

/-- 合わない人の成功は使い始める前に離れた場合に限る。 -/
theorem Journey.End.success_iff_of_unfit (e : j.End) (h : ¬j.Fits) :
    e.Success ↔ ∃ s path early, e = .left s path early := by
  cases e with
  | left s path early => exact ⟨fun _ => ⟨s, path, early, rfl⟩, fun _ => h⟩
  | used o =>
    cases o with
    | success u => exact (h ⟨u⟩).elim
    | failure => simp [Success, Discipline.Accepts]

/-- 検算。使い始めただけでは成功しない。 -/
example (as : List Persona.Action) (tr : t.Trace as) (miss : ¬t.Achieved as) :
    ¬Journey.End.Success (j := j) (.used (.failure as tr miss)) := id

end Knowledge.Promotion
