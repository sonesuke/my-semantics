import Knowledge.Promotion.LandingPage.Model

/-! # 検討している人が読む README -/

namespace Knowledge.Promotion

open Development Documentation

/-! ## 検討している人の問い -/

/-- 自分の目的を達成できるか -/
def Readme.Question.achievable : Topic := ⟨"自分の目的を達成できるか"⟩

/-- 費用はどれくらいか -/
def Readme.Question.cost : Topic := ⟨"費用はどれくらいか"⟩

/-- 使い始めるかを決める目的。開発に加わる人はいないので、ビルドや開発の手順の問いは持たない。 -/
def Readme.purpose : Purpose where
  needs t := t = Readme.Question.achievable ∨ t = Readme.Question.cost

/-- 検討している人。README の読者の役割は、これだけである。 -/
def Readme.reader : Role := ⟨[Readme.purpose], by simp⟩

/-! ## 働きと種類 -/

/-- 達成できる目的。達成した目的と向かない目的を、具体的に箇条書きで並べる。 -/
def Readme.Move.achievable : Move where
  name := "達成できる目的"
  answers t := t = Readme.Question.achievable
  style s := s.diction.Concrete ∧ s.format.Bulleted

/-- 費用。習得と一回の利用の時間、逆転する回数を、具体的に表で示す。 -/
def Readme.Move.cost : Move where
  name := "費用"
  answers t := t = Readme.Question.cost
  style s := s.diction.Concrete ∧ s.format.Tabular ∧ s.format.ShortCells

/-- README の種類。達成できるかを先に答え、達成できる人だけが費用を読む。言い直さない。 -/
def Readme.genre : Genre where
  moves := [Readme.Move.achievable, Readme.Move.cost]
  style ss := Diction.NoRephrasing (ss.map (·.diction))

theorem Readme.focused : Focused Readme.genre Readme.purpose := by
  simp [Focused, Readme.genre, Readme.Move.achievable, Readme.Move.cost, Readme.purpose]

/-- 検算。種類に従う README は、ビルドの手順を述べない。 -/
example {d : Document} (hg : d.genre = Readme.genre) (hc : d.Conforms) :
    ∀ sec ∈ d.sections, ∀ p, sec.States p → p.topic ≠ ⟨"どうビルドするか"⟩ := by
  intro sec hs p hp he
  have := Readme.focused.stated hg hc sec hs p hp
  simp [Readme.purpose, Readme.Question.achievable, Readme.Question.cost, he] at this

/-- README で出会う場所。検討している人が読み、使い始める段階へ進む。
読者の役割と文書の種類が合わず、主張から作った事柄だけを述べていなければ作れない。 -/
noncomputable def Readme.place {s : Repository} (search : Nat) (R : Reader) (d : Document) (time : Nat → Nat)
    (ss : List (Statement s)) (_ : R.role = Readme.reader) (_ : d.genre = Readme.genre)
    (_ : (Statement.writer ss Readme.genre).Faithful d) : Place :=
  Place.document "README" .considering .usingProduct rfl search R d time

/-! ## 段階の移り変わり -/

variable {s : Repository} {sl sr : Nat} {Rl Rr : Reader} {dl dr : Document} {tl tr : Nat → Nat}
  {ssl ssr : List (Statement s)}
  {rl : Rl.role = LandingPage.reader} {gl : dl.genre = LandingPage.genre}
  {fl : (Statement.writer ssl LandingPage.genre).Faithful dl}
  {rr : Rr.role = Readme.reader} {gr : dr.genre = Readme.genre}
  {fr : (Statement.writer ssr Readme.genre).Faithful dr}

/-- ランディングページから README を経て、使い始めへつながる。 -/
theorem Readme.route :
    Route .aware [LandingPage.place sl Rl dl tl ssl rl gl fl, Readme.place sr Rr dr tr ssr rr gr fr] .usingProduct :=
  .step (LandingPage.place sl Rl dl tl ssl rl gl fl)
    (.step (Readme.place sr Rr dr tr ssr rr gr fr) (.stop .usingProduct))

/-- 検算。README を先に置くと、知った人から使い始めへはつながらない。 -/
example :
    ¬Route .aware [Readme.place sr Rr dr tr ssr rr gr fr, LandingPage.place sl Rl dl tl ssl rl gl fl]
      .usingProduct := by
  intro h
  have first : ∀ {a ps b}, Route a ps b → ∀ p qs, ps = p :: qs → p.before = a := by
    intro a ps b h p qs e
    cases h with
    | stop => cases e
    | step => cases e; rfl
  exact absurd (first h _ _ rfl) (show Stage.considering ≠ .aware by decide)

/-- 検算。知る場所と、使って目的を確かめる場所を前後に置けば、ジャーニーになる。 -/
example {fs} (t : Persona.Trial fs) : Nonempty (Journey t) :=
  let a : Place := ⟨"検索結果", .unaware, .aware, rfl, 1, 1⟩
  let z : Place := ⟨"集計結果", .usingProduct, .achieved, rfl, 0, 0⟩
  let l := LandingPage.place sl Rl dl tl ssl rl gl fl
  let r := Readme.place sr Rr dr tr ssr rr gr fr
  ⟨⟨[a, l, r, z], .step a (.step l (.step r (.step z (.stop _))))⟩⟩

end Knowledge.Promotion
