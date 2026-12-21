import Knowledge.Promotion.Claim.Model
import Knowledge.Documentation.Model

/-! # 知った人が読むランディングページ -/

namespace Knowledge.Promotion

open Development Documentation

/-- 支える。`c.Supports p` は「主張 `c` の試行と結果が、事柄 `p` の言うことを裏付ける」。
事柄は本文から読み取るので中身を置かず、読んで判断する。別の形式や別の結果の事柄は支えない。 -/
opaque Claim.Supports {s : Repository} {fs : List Factor} {t : Persona.Trial fs} {o : Validation.Outcome t} :
  Claim s t o → Point → Prop

/-- 文書が述べる主張。事柄を、それを支える主張に結び付け、試行と結果を伴わない事柄を述べさせない。
結果は達成でも未達でもよいので、向かない目的も述べられる。 -/
structure Statement (s : Repository) where
  {fs : List Factor}
  trial : Persona.Trial fs -- 誰の何の目的か
  outcome : Validation.Outcome trial -- 達成か未達か
  claim : Claim s trial outcome -- 主張の根拠
  point : Point -- 文書が述べる事柄
  supports : claim.Supports point -- 主張が事柄を支える

/-- 主張だけを伝えたいこととする書き手。 -/
def Statement.writer {s : Repository} (ss : List (Statement s)) (g : Genre) : Writer :=
  ⟨⟨ss.map (·.point)⟩, g⟩

variable {s : Repository}

/-- 意味を保つ文書のどの節も、主張が支える事柄だけを述べる。 -/
theorem Statement.stated {ss : List (Statement s)} {g : Genre} {d : Document}
    (h : (Statement.writer ss g).Faithful d) :
    ∀ sec ∈ d.sections, ∀ p, sec.States p → ∃ st ∈ ss, st.point = p ∧ st.claim.Supports p := by
  intro sec hs p hp
  obtain ⟨st, hm, rfl⟩ : ∃ st ∈ ss, st.point = p := by simpa [Statement.writer] using h.2 sec hs p hp
  exact ⟨st, hm, rfl, st.supports⟩

/-- 検算。試行で達成できなかった主張からも、それが支える事柄を作れる。 -/
example {fs} {t : Persona.Trial fs} {as tr miss} (c : Claim s t (.failure as tr miss)) (p : Point)
    (h : c.Supports p) : Nonempty (Statement s) := ⟨⟨t, _, c, p, h⟩⟩

/-- 種類のどの働きも、目的が答えを要る問いにだけ答える。問いに答えない記述は読む費用を増やすだけなので、
種類の段で持たせない。 -/
def Focused (g : Genre) (u : Purpose) : Prop :=
  ∀ m ∈ g.moves, ∀ t, m.answers t → u.needs t

/-- 種類に従う文書は、目的が答えを要る問いの事柄だけを述べる。 -/
theorem Focused.stated {g : Genre} {u : Purpose} (h : Focused g u) {d : Document}
    (hg : d.genre = g) (hc : d.Conforms) : ∀ sec ∈ d.sections, ∀ p, sec.States p → u.needs p.topic := by
  intro sec hs p hp
  obtain ⟨m, ⟨hm, _⟩, ha⟩ := hc.2.2.2 sec hs p hp
  exact h m (hg ▸ hm) _ ha

/-! ## 知った人の問い -/

/-- これは何か -/
def LandingPage.Question.what : Topic := ⟨"これは何か"⟩

/-- 自分に関係あるか -/
def LandingPage.Question.relevant : Topic := ⟨"自分に関係あるか"⟩

/-- 関係あるかを決める目的。決めた人だけが README へ進む。 -/
def LandingPage.purpose : Purpose where
  needs t := t = LandingPage.Question.what ∨ t = LandingPage.Question.relevant

/-- 知った人。ランディングページの読者の役割。 -/
def LandingPage.reader : Role := ⟨[LandingPage.purpose], by simp⟩

/-! ## 働きと種類 -/

/-- 何か。言い切り、具体的に書く。 -/
def LandingPage.Move.what : Move where
  name := "何か"
  answers t := t = LandingPage.Question.what
  style s := s.constructions.Assertive ∧ s.diction.Concrete

/-- 関係あるか。合う目的と向かない目的を、具体的に箇条書きで並べる。 -/
def LandingPage.Move.relevant : Move where
  name := "関係あるか"
  answers t := t = LandingPage.Question.relevant
  style s := s.diction.Concrete ∧ s.format.Bulleted

/-- ランディングページの種類。何かを先に述べ、関係あるかで読み終える。言い直さない。 -/
def LandingPage.genre : Genre where
  moves := [LandingPage.Move.what, LandingPage.Move.relevant]
  style ss := Diction.NoRephrasing (ss.map (·.diction))

theorem LandingPage.focused : Focused LandingPage.genre LandingPage.purpose := by
  simp [Focused, LandingPage.genre, LandingPage.Move.what, LandingPage.Move.relevant, LandingPage.purpose]

/-- ランディングページで出会う場所。知った人が読み、検討する段階へ進む。
読者の役割と文書の種類が合わず、主張が支える事柄だけを述べていなければ作れない。 -/
noncomputable def LandingPage.place (search : Nat) (R : Reader) (d : Document) (time : Nat → Nat)
    (ss : List (Statement s)) (_ : R.role = LandingPage.reader) (_ : d.genre = LandingPage.genre)
    (_ : (Statement.writer ss LandingPage.genre).Faithful d) : Place :=
  Place.document "ランディングページ" .aware .considering rfl search R d time

end Knowledge.Promotion
