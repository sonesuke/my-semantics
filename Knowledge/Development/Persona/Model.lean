import Knowledge.Development.Actor.Model

/-! # ペルソナ -/

namespace Knowledge.Development

/-- ペルソナ。アクターの代表的な個体。同じ目的で同じ操作をする個体の違いを比べるため、
背景知識と嗜好を個体に持たせる。人にも外部システムにも当てはまるように、どちらも言葉で記す。 -/
structure Persona where
  actor : Actor                     -- 所属するアクター
  member : actor                    -- その種類の個体
  backgroundKnowledge : List String -- 背景知識
  preferences : List String         -- 嗜好

/-- ペルソナの目的。アクターの目的が変わったときに写しがずれないよう、所属先から引く。 -/
def Persona.goals (p : Persona) : List Goal := p.actor.goals

/-- 同じアクターに属するペルソナは目的を共有する。 -/
theorem Persona.goals_eq_of_actor_eq (p q : Persona) (h : p.actor = q.actor) :
    p.goals = q.goals := by
  rw [Persona.goals, Persona.goals, h]

-- 同じ ATM で出金する二人。メニューを初めて見る人と位置を覚えている人。
example (first regular : (⟨"ATM の利用者", [⟨"現金を手に入れる"⟩]⟩ : Actor)) :
    let user : Actor := ⟨"ATM の利用者", [⟨"現金を手に入れる"⟩]⟩
    let p : Persona := ⟨user, first, [], ["案内を読みたい"]⟩
    let q : Persona := ⟨user, regular, ["出金は左上"], ["手早く済ませたい"]⟩
    p.goals = q.goals ∧ p.backgroundKnowledge ≠ q.backgroundKnowledge ∧
      p.preferences ≠ q.preferences := by
  simp [Persona.goals]

end Knowledge.Development
