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

-- 人。ATM の利用者は、現金を手に入れることも、残高を知ることも望む。
example :
    let user : Actor := ⟨"ATM の利用者", [⟨"現金を手に入れる"⟩, ⟨"残高を知る"⟩]⟩
    ⟨"現金を手に入れる"⟩ ∈ user.goals ∧ ⟨"残高を知る"⟩ ∈ user.goals := by
  simp

-- 外部システム。会計システムが銀行の API を使う目的。
example :
    let accounting : Actor := ⟨"会計システム", [⟨"請求と入金を照合する"⟩]⟩
    ⟨"請求と入金を照合する"⟩ ∈ accounting.goals := by
  simp

/-- アクターの型。種類ごとに、その値の型がある（利用者の型の値が john）。 -/
opaque Actor.Member : Actor → Type

instance : CoeSort Actor Type := ⟨Actor.Member⟩

/-- アクターの値。どの種類の、どの値か（利用者の john）。どの種類の値も、アクターの値である。 -/
abbrev Actor.Value : Type := Σ a : Actor, a

/-- アクターの値の種類（john の種類は利用者）。 -/
abbrev Actor.Value.actor (v : Actor.Value) : Actor := v.1

end Knowledge.Development
