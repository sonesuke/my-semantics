/-! # 役割

読み手に期待される、何のために読み、何に答えが要るか。承認者など。文書の種類と同じく、期待の側にある。 -/

namespace Knowledge.Documentation

/-- 話題。読む人が答えを知りたい問い。名前で区別する。 -/
structure Topic where
  name : String  -- 名前
deriving Inhabited

/-- 目的。読後にできるようになってほしいこと。説明の再生に加え、新しい事例の判断や反例の識別を含む。 -/
opaque Purpose : Type

/-- `g.Needs t` は「目的 `g` を果たすには、話題 `t` について答えが要る」。 -/
opaque Purpose.Needs : Purpose → Topic → Prop

/-- 役割。読み手に期待される目的。 -/
structure Role where
  purposes : List Purpose            -- 目的
  purposes_nonempty : purposes ≠ []  -- 目的は空でない

end Knowledge.Documentation
