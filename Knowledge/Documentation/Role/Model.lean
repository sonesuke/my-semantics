/-! # 役割

読み手に期待される、何のために読み、何に答えが要るか。承認者など。文書の種類と同じく、期待の側にある。 -/

namespace Knowledge.Documentation

/-- 話題。読む人が答えを知りたい問い。名前で区別する。 -/
structure Topic where
  name : String  -- 名前
deriving Inhabited

/-- 目的。読後にできるようになってほしいこと。目的を果たすのに答えが要る話題を持つ。 -/
structure Purpose where
  needs : Topic → Prop  -- needs t：目的を果たすには、話題 t について答えが要る

/-- 役割。読み手に期待される目的。 -/
structure Role where
  purposes : List Purpose            -- 目的
  purposes_nonempty : purposes ≠ []  -- 目的は空でない

end Knowledge.Documentation
