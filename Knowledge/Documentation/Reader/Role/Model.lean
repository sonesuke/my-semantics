import Knowledge.Documentation.Reader.MentalModel.Model

/-! # 役割

読み手に期待される、何のために読み、何に答えが要るか。承認者など。文書の種類と同じく、期待の側にあり、
実際に読む人の頭の中や費用とは別のもの。 -/

namespace Knowledge.Documentation

/-- 話題。読む人が答えを知りたい問い。どの問いに答えが要るかは役割の目的が決め、
書き手は内容の事柄がどの問いに答えるかを決め（`Content.topic`）、種類はその答えをどの働きの節に置くかを決める（`Genre.place`）。
話題どうしは名前で区別する。 -/
structure Topic where
  name : String  -- 名前

/-- 目的。読後にできるようになってほしいこと。説明の再生に加え、新しい事例の判断や反例の識別を含む。 -/
opaque Purpose : Type

/-- `g.Needs t` は「目的 `g` を果たすには、話題 `t` について答えが要る」。 -/
opaque Purpose.Needs : Purpose → Topic → Prop

/-- 役割。読み手に期待される目的と、何をもって目的に十分に応答できたとするか。
十分な応答には、情報不足のときの「判断できない」も含み得る。 -/
structure Role where
  purposes : List Purpose                   -- 目的
  purposes_nonempty : purposes ≠ []         -- 目的は空でない
  sufficient : MentalModel → Purpose → Prop  -- sufficient K g：頭の中のモデルが K のとき、目的 g に十分に応答できる

/-- 理解している。すべての目的について十分に応答できる。判定は目的の範囲に限る。 -/
def Role.Understands (r : Role) (K : MentalModel) : Prop :=
  ∀ g ∈ r.purposes, r.sufficient K g

end Knowledge.Documentation
