import Knowledge.Development.Persona.Trial

/-! # 習得後の利用結果 -/

namespace Knowledge.Development.Persona.Trial

variable {fs : List Factor} (t : Trial fs)

/-- 今回覚えること。既に知っている項目は重ねて覚えない。 -/
def missing (required : List String) : List String :=
  required.eraseDups.filter fun k => k ∉ t.persona.backgroundKnowledge

/-- 習得後の試行。選択に使う背景知識だけを増やし、目的や実装は変えない。 -/
def afterLearning (required : List String) : Trial fs :=
  { t with persona := { t.persona with
      backgroundKnowledge := t.persona.backgroundKnowledge ++ t.missing required } }

/-- 習得開始を時刻 0 とした利用結果。時計の単位はそろえる。
習得後に目的に取りかかり、探す、迷う、待つ、やり直す時間も達成までの経過に含める。
時計の読みは観測で与え、達成は習得後に自分で選んだ操作の結果で確かめる。 -/
structure Use where
  required : List String                  -- 必要な知識
  learnedAt : Nat                         -- 足りない知識を身につけた時刻
  known : t.missing required = [] → learnedAt = 0 -- 既知なら習得は不要
  startedAt : Nat                         -- 目的に取りかかった時刻
  ready : learnedAt ≤ startedAt           -- 習得と利用は重ならない
  actions : List Action                   -- 選んだ操作
  achieved : (t.afterLearning required).Achieved actions -- 実装を使って達成した証拠
  achievedAt : Nat                        -- 目的を達成した時刻
  ordered : startedAt ≤ achievedAt        -- 開始から達成までを測れる

end Knowledge.Development.Persona.Trial
