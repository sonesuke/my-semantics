/-! # アクターのモデル

アクターは、システムの外にいて、成果物を使う者（人や、別のシステム）の種類である。`Development/` のほかの節に依存しない。 -/

namespace Knowledge.Development

/-- アクター。成果物を使う者の種類（利用者、開発者など）。 -/
structure Actor where
  name : String  -- 名前

/-- アクターの型。種類ごとに、その値の型がある（利用者の型の値が john）。 -/
opaque Actor.Member : Actor → Type

instance : CoeSort Actor Type := ⟨Actor.Member⟩

/-- アクターの値。どの種類の、どの値か（利用者の john）。どの種類の値も、アクターの値である。 -/
abbrev Actor.Value : Type := Σ a : Actor, a

/-- アクターの値の種類（john の種類は利用者）。 -/
abbrev Actor.Value.actor (v : Actor.Value) : Actor := v.1

end Knowledge.Development
