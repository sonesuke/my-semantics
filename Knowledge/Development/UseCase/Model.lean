import Knowledge.Development.Persona.Model
import Knowledge.Documentation.Model

/-! # ユースケースのモデル

ユースケースは、使い方を表す。言及した因子と水準で、始まりの状態と、振る舞いの名前と引数の列と、終わりの状態を書く。
状態を形づくる因子と水準は、ユースケースから洗い出す。 -/

namespace Knowledge.Development

/-! ## 状態 -/

/-- 水準。因子がとる値（「ログイン済み」「未ログイン」など）。値の幅を一つの水準にしてよい（応答時間の「3 秒以内」「3 秒より長い」）。 -/
opaque Level : Type

/-- 因子。状態や引数を形づくる変数で、とりうる水準を持つ（ID 欄、入れる ID）。名前で区別する。 -/
structure Factor where
  name : String         -- 名前
  levels : List Level   -- とりうる水準

/-- 水準の並びが、因子の並びに合う。因子と水準が同じ数だけあり、どの水準も、同じ位置の因子がとりうる水準である。 -/
def Factor.Fits : List Factor → List Level → Prop
  | [], [] => True
  | f :: fs, l :: ls => l ∈ f.levels ∧ Factor.Fits fs ls
  | _, _ => False

/-- 状態。どの因子が、どの水準をとっているか（ID 欄 = john、ログイン中の人 = なし）。引数も同じ形で表す（入れる ID = john）。 -/
abbrev Factor.Case (fs : List Factor) : Type :=
  {ls : List Level // Factor.Fits fs ls}

/-! ## ユースケース -/

/-- ユースケースの一歩。操作する者と、当てる振る舞いの名前と、言及した引数。操作する者は、一歩ごとに違ってよい（alice が止め、bob が送る）。 -/
structure UseCase.Step where
  actor : Persona             -- 操作する者（ペルソナ）
  name : String               -- 振る舞いの名前
  params : List Factor        -- 言及した引数の因子（言及した水準だけを持つ）
  arg : Factor.Case params    -- 言及した引数

/-- ユースケース。主体（「john が」）が、始まりの状態から、振る舞いを名前で指して引数を渡し、順に当てて、期待値（終わりの状態）に着く。
途中で操作する者が替わっても、使い方を想定した目的は主体に結び付く。 -/
structure UseCase where
  name : String                   -- 名前（何を確かめる使い方か）
  subject : Persona               -- 主体となるペルソナ
  goal : Goal                     -- 主体が達成しようとする目的
  goal_mem : goal ∈ subject.goals  -- 主体のアクターが持つ目的であること
  factors : List Factor           -- 言及した因子（言及した水準だけを持つ）
  start : Factor.Case factors     -- 始まりの状態
  steps : List UseCase.Step       -- 列（当てる順に、振る舞いの名前と言及した引数）
  expected : Factor.Case factors  -- 期待値（終わりの状態）

/-- ユースケースが語るアクター。主体と、一歩を操作する者の種類。 -/
def UseCase.actors (u : UseCase) : List Actor :=
  u.subject.actor :: u.steps.map (·.actor.actor)

/-- 主体の種類は、ユースケースが語るアクターにある。 -/
theorem UseCase.subject_mem_actors (u : UseCase) : u.subject.actor ∈ u.actors :=
  List.mem_cons_self

-- 経理担当者が照合を依頼し、会計システムが明細を取得する。
example (clerk : (⟨"経理担当者", [⟨"入金を照合する"⟩, ⟨"未入金を督促する"⟩]⟩ : Actor))
    (app : (⟨"会計システム", []⟩ : Actor)) :
    let person : Persona := ⟨_, clerk, [], []⟩
    let system : Persona := ⟨_, app, ["銀行 API の仕様"], ["一括取得"]⟩
    let empty : Factor.Case [] := ⟨[], trivial⟩
    let u : UseCase := ⟨"自動照合", person, ⟨"入金を照合する"⟩, List.mem_cons_self, [], empty,
      [⟨person, "照合を依頼", [], empty⟩, ⟨system, "明細を取得", [], empty⟩], empty⟩
    let v : UseCase := { u with name := "手動照合", steps := [⟨person, "明細を入力", [], empty⟩] }
    let pending : Goal := ⟨"未入金を督促する"⟩
    u.subject = person ∧ u.steps.map (·.actor) = [person, system] ∧
      person ≠ system ∧ u.actors = [person.actor, person.actor, system.actor] ∧
      u.goal = v.goal ∧ u.steps.map (·.name) ≠ v.steps.map (·.name) ∧
      pending ∈ person.goals ∧ pending ∉ [u, v].map (·.goal) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, by simp, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
  intro h
  have := congrArg (fun p : Persona => p.actor.name) h
  simp at this

end Knowledge.Development
