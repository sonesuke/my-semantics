/-! # アクターのモデル

アクターは、システムの外にいて、成果物を使う者（人や、別のシステム）の種類である。`Development/` のほかの節に依存しない。 -/

namespace Knowledge.Development

/-- 目的。アクターが成果物を使って達成したいこと。
異なる使い方に共通する目的を表せるように、操作列やシステムの終了状態を含めない。 -/
structure Goal where
  description : String  -- 達成したいこと

/-- アクター。成果物を使う者の種類（利用者、開発者など）。
同じ種類のアクターがいくつもの目的で成果物を使うので、目的をリストで持つ。 -/
structure Actor where
  name : String            -- 名前
  goals : List Goal := []  -- 成果物を使う目的

/-- アクターの型。種類ごとに、その値の型がある。 -/
opaque Actor.Member : Actor → Type

instance : CoeSort Actor Type := ⟨Actor.Member⟩

end Knowledge.Development
