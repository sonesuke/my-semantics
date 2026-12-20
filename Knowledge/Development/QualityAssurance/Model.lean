import Knowledge.Development.Behavior.Model
import Knowledge.Development.Constraint.Model
import Knowledge.Discipline.Model

/-! # 検査設計 -/

namespace Knowledge.Development

open Knowledge.Discipline (Admits Justification)

/-- 検査設計の対象。名前だけで結ぶと、同じ名前の振る舞いに水準を足しても古い設計が通ってしまう。 -/
inductive TestDesign.Target where
  | behavior (b : Behavior)
  | useCase (u : UseCase)
  | constraint (c : Constraint)

/-- 覆う単位。操作できる状態と引数の組を漏れなく見る。操作列の照合と制約への適合は、それぞれ全体で一つ。 -/
def TestDesign.Target.Case : TestDesign.Target → Type
  | .behavior b => b.guard.Case
  | .useCase _ | .constraint _ => Unit

/-- 組み合わせを指定して検査する手段。どの手段も実装を動かして仕様と照らし、手段で照らす相手は変わらない。
試行では操作をペルソナが選ぶので、別に扱う。 -/
inductive TestDesign.Method where
  | automated  -- 従来の自動（仕様の期待値をテストコードに書き写して照らす）
  | ai         -- AI の実動作
  | human      -- 人の実動作

/-- 検査項目。手段を選んだ判断を項目に残す。試行は対のユースケースの主体と目的で行う。
意図や目的と照らすことは仕様と照らす検証ではなく妥当性確認の側にあり、品質保証ではこの試行として実施する。 -/
inductive TestDesign.Item : Target → Type where
  | check {t : Target} (cases : List t.Case) (method : Method) (judgment : String) : Item t
  | trial {u : UseCase} (persona : Persona) (goal : Goal) (subject : persona = u.subject)
      (purpose : goal = u.goal) (judgment : String) : Item (.useCase u)

/-- 項目の受け持ち。試行で確かめるのは目的を達成できるかで、個々の操作の組み合わせには数えない。 -/
def TestDesign.Item.Covers {t : Target} (i : Item t) (x : t.Case) : Prop :=
  match i with
  | .check cases _ _ => x ∈ cases
  | .trial .. => True

/-- 対象一つの検査設計。複数の手段で同じ組を確かめてもよい。省略の理由も対象の組ごとに残す。 -/
structure TestDesign where
  target : TestDesign.Target                  -- 対の仕様の項目
  items : List (TestDesign.Item target)        -- 検査項目
  omission : target.Case → Option Justification -- 覆わない部分の理由

/-- 項目を合わせて覆う。覆わない組にはその組の理由を要する（逸脱＋理由の段）。 -/
def TestDesign.Covers (d : TestDesign) : Prop :=
  ∀ x, Admits (∃ i ∈ d.items, i.Covers x) (d.omission x = some ·)

/-- 理由のない組は、どれかの検査項目で確かめる。 -/
theorem TestDesign.Covers.checked {d : TestDesign} (h : d.Covers) (x : d.target.Case)
    (hx : d.omission x = none) : ∃ i ∈ d.items, i.Covers x := by
  rcases h x with checked | ⟨_, reason⟩
  · exact checked
  · simp [hx] at reason

/-- 検算。検査項目がなくても、すべての組を省く理由があれば通る。 -/
example (t : TestDesign.Target) (j : Justification) :
    (TestDesign.mk t [] (fun _ => some j)).Covers :=
  fun _ => .inr ⟨j, rfl⟩

/-- 検算。組が一つでもあれば、項目も理由もない設計は通らない。 -/
example (b : Behavior) (x : b.guard.Case) :
    ¬(TestDesign.mk (.behavior b) [] (fun _ => none)).Covers := by
  intro h
  obtain ⟨i, hi, _⟩ := h.checked x rfl
  exact List.not_mem_nil hi

/-- 検算。別の手段で分担して全体を覆えば、省く理由はいらない。 -/
example (b : Behavior) (xs ys : List b.guard.Case) (h : ∀ x, x ∈ xs ∨ x ∈ ys) :
    (TestDesign.mk (.behavior b)
      [.check xs .automated "入力の水準を網羅する", .check ys .human "表示を目で読む"]
      (fun _ => none)).Covers := by
  intro x
  apply Or.inl
  rcases h x with hx | hy
  · exact ⟨_, .head _, hx⟩
  · exact ⟨_, .tail _ (.head _), hy⟩

/-- 検算。主体に目的だけを伝えて試す項目で、対のユースケースを覆える。 -/
example (u : UseCase) :
    (TestDesign.mk (.useCase u) [.trial u.subject u.goal rfl rfl "手順を自分で選べるかを見る"]
      (fun _ => none)).Covers :=
  fun _ => .inl ⟨_, .head _, trivial⟩

end Knowledge.Development
