import Knowledge.Promotion.ReleaseNote.Model
import Knowledge.Documentation.Model

/-! # リリースノートの読者と文書の種類 -/

namespace Knowledge.Promotion

open Development Documentation

namespace ReleaseNote

/-- 使っている人の問い。 -/
def Question.changed : Topic := ⟨"何が変わったか"⟩

/-- 使っている人の問い。取り上げられるものが使い方に響くので、出なくなるものが答える。 -/
def Question.affects : Topic := ⟨"自分の使い方に響くか"⟩

/-- 述べる部分。加わるもの・出なくなるものはデプロイと輪から決まる並びのまま持ち、書き手が選べないようにする。 -/
inductive Part (s : Repository) where
  | removed (bs : List Behavior) -- 出なくなる振る舞い
  | added (bs : List Behavior) -- 加わる振る舞い
  | claim (c : Backed s) -- 主張

/-- 部分が答える問い。 -/
def Part.topic {s : Repository} : Part s → Topic
  | .removed _ => Question.affects
  | .added _ => Question.changed
  | .claim _ => Question.changed

variable {s : Repository} {w : Nat}

/-- 述べなければならない部分。出なくなるもの・加わるものは、なくても、ないことを伝える。 -/
noncomputable def parts (n : ReleaseNote s w) : List (Part s) :=
  [.removed n.removed, .added n.added] ++ n.claims.map .claim

/-- 使っている人。部分の問いに答えが要る。 -/
noncomputable def reader (n : ReleaseNote s w) : Role :=
  ⟨[⟨fun t => ∃ x ∈ n.parts, x.topic = t⟩], by simp⟩

/-- 出なくなるもの。取り上げられるものを先に置き、省けない。 -/
def Move.removed : Documentation.Move where
  name := "出なくなるもの"
  answers t := t = Question.affects
  style s := s.diction.Concrete ∧ s.format.Bulleted

/-- 加わるもの。主張もここに置く。 -/
def Move.added : Documentation.Move where
  name := "加わるもの"
  answers t := t = Question.changed
  style s := s.diction.Concrete ∧ s.format.Bulleted

/-- リリースノートの文書の種類。 -/
def genre : Genre where
  moves := [Move.removed, Move.added]
  style ss := Diction.NoRephrasing (ss.map (·.diction))

/-- 事柄が部分を述べる。どう書くかとは独立に決まる。 -/
opaque States (n : ReleaseNote s w) : Part s → Point → Prop

/-- 内容がリリースノートを表す。部分ごとに述べる事柄があり、部分を述べない事柄はない。
主張の型を通らない宣伝文句は、どの部分も述べないので書けない。 -/
structure Describes (n : ReleaseNote s w) (content : Content) : Prop where
  complete : ∀ x ∈ n.parts, ∃ q ∈ content.points, n.States x q ∧ q.topic = x.topic -- どの部分も述べる
  sound : ∀ q ∈ content.points, ∃ x ∈ n.parts, n.States x q ∧ q.topic = x.topic -- 部分だけを述べる

/-- 書き手。 -/
def writer (content : Content) : Writer := ⟨content, genre⟩

variable {n : ReleaseNote s w} {content : Content} {sections : List Section}

/-- 出なくなるものは、その見出しの節で述べられる。 -/
theorem Describes.removed_stated (h : n.Describes content)
    (hf : (writer content).Faithful ⟨genre, sections⟩) (hc : (writer content).Follows ⟨genre, sections⟩) :
    ∃ sec ∈ sections, sec.heading = Move.removed.name ∧ ∃ q, sec.States q ∧ n.States (.removed n.removed) q := by
  obtain ⟨q, hq, hs, ht⟩ := h.complete (.removed n.removed) (by simp [parts])
  obtain ⟨sec, hsec, hqs⟩ := hf.1 q hq
  obtain ⟨m, ⟨hm, hname⟩, ha⟩ := hc.2.2.2.2 sec hsec q hqs
  refine ⟨sec, hsec, ?_, q, hqs, hs⟩
  rw [← hname]
  simp only [genre, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · rfl
  · simp [Move.added, ht, Part.topic, Question.affects, Question.changed] at ha

/-- 内容を理解すれば、使っている人の問いに答えられる。 -/
theorem Describes.fulfilled (h : n.Describes content) {K : MentalModel} (hu : K.Understands (writer content)) :
    n.reader.Fulfilled K := by
  intro g hg t ht
  simp only [reader, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  obtain ⟨x, hx, rfl⟩ := ht
  obtain ⟨q, hq, _, htop⟩ := h.complete x hx
  exact ⟨q, hu q hq, htop⟩

/-- 検算。出なくなるものの節を省いたリリースノートは並びに従わない。 -/
example (h : sections.map (·.heading) = ["加わるもの"]) : ¬(Document.mk genre sections).Ordered := by
  simp only [Document.Ordered, genre, h]; decide

end ReleaseNote
end Knowledge.Promotion
