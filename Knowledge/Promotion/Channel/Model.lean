import Knowledge.Promotion.Model
import Knowledge.Development.Repository.Deploy
import Knowledge.Development.Validation.Comparison

/-! # チャネルにいる人と、知らせてよいこと -/

namespace Knowledge.Promotion

open Development

/-- 届く相手。利用前には所属する輪がない。利用中なら、いちばん広い輪までのどれかにいる。
輪の上限は提供先の区分で決まり、直近のデプロイの範囲とは限らない。 -/
structure Recipient (widest : Nat) where
  persona : Persona -- 誰か
  stage : Stage -- 出会うときの段階
  ring : Option (Fin (widest + 1)) -- 既存ユーザーの輪
  beforeUse : ring = none ↔ stage.rank < Stage.usingProduct.rank -- 利用前だけ輪がない

/-- チャネル。届き始める範囲を相手ごとに持つ。掲載を取り下げられるかと、
掲載物がいつまで残るかは別々に比べられるようにする。 -/
structure Channel (widest : Nat) where
  audience : Recipient widest → Nat → Prop -- 誰がどの範囲からいるか
  remains : Nat → Prop -- 掲載からの経過時間ごとに掲載物が残るか
  retractable : Bool -- 掲載を戻せるか
  owned : Bool -- 自分で持っているか
  accepts : String → Prop -- 載せられる文面の制約

variable {w : Nat} {c : Channel w} {r : Recipient w} {k l : Nat}

/-- 告知の範囲を広げると、それまでの相手にも届く。 -/
def Channel.Reaches (c : Channel w) (k : Nat) (r : Recipient w) : Prop :=
  ∃ n ≤ k, c.audience r n

theorem Channel.Reaches.mono (h : c.Reaches k r) (hle : k ≤ l) : c.Reaches l r :=
  let ⟨n, hn, hr⟩ := h
  ⟨n, Nat.le_trans hn hle, hr⟩

/-- 新しく来たときに着く輪か、すでにいる輪。告知の範囲とは独立に決まる。 -/
def Recipient.destination (r : Recipient w) : Nat :=
  (r.ring.map Fin.val).getD w

/-- 一つの主張を導ける根拠の列を引数で受け取る。同じ根拠のすべてが、
届くどの人からも今見えなければ、その主張を一緒には知らせられない。 -/
def Channel.CanAnnounce (c : Channel w) (k : Nat) (s : Repository)
    (derives : List Behavior → Prop) : Prop :=
  ∃ bs, derives bs ∧ Discipline.Accepts (fun basis : List Behavior => basis ≠ [] ∧
    ∀ b ∈ basis, b.Exposed ∧ ∀ r, c.Reaches k r → s.LiveAt r.destination b) bs

variable {s : Repository} {derives : List Behavior → Prop}

/-- 混在するチャネルでも、一人ずつ着く輪で根拠を取り出せる。 -/
theorem Channel.CanAnnounce.at_destination (h : c.CanAnnounce k s derives) (hr : c.Reaches k r) :
    ∃ bs, derives bs ∧ bs ≠ [] ∧ ∀ b ∈ bs, b.Exposed ∧ s.LiveAt r.destination b := by
  obtain ⟨bs, hd, hn, hall⟩ := h
  exact ⟨bs, hd, hn, fun b hb => ⟨(hall b hb).1, (hall b hb).2 r hr⟩⟩

/-- 利用前の人が一人でもいれば、いちばん広い輪で根拠がそろう。 -/
theorem Channel.CanAnnounce.widest (h : c.CanAnnounce k s derives) (hr : c.Reaches k r)
    (early : r.stage.rank < Stage.usingProduct.rank) :
    ∃ bs, derives bs ∧ bs ≠ [] ∧ ∀ b ∈ bs, b.Exposed ∧ s.LiveAt w b := by
  simpa [Recipient.destination, r.beforeUse.mpr early] using h.at_destination hr

/-- 既存ユーザーだけなら、各人の輪で根拠がそろえば十分。 -/
theorem Channel.canAnnounce_existing (bs : List Behavior) (hd : derives bs) (hn : bs ≠ [])
    (he : ∀ b ∈ bs, b.Exposed)
    (users : ∀ r, c.Reaches k r → ∃ i, r.ring = some i ∧ ∀ b ∈ bs, s.LiveAt i.val b) :
    c.CanAnnounce k s derives := by
  refine ⟨bs, hd, hn, fun b hb => ⟨he b hb, fun r hr => ?_⟩⟩
  obtain ⟨i, hi, live⟩ := users r hr
  simpa [Recipient.destination, hi] using live b hb

/-- 検算。狭い輪で使えても、新しく来る人にはその振る舞いだけを根拠に知らせられない。 -/
example (hr : c.Reaches k r) (early : r.stage = .considering) (b : Behavior)
    (missing : ¬s.LiveAt w b) : ¬c.CanAnnounce k s (· = [b]) := by
  intro h
  obtain ⟨_, rfl, _, hall⟩ := h.widest hr (by simp [early, Stage.rank])
  exact missing (hall b (by simp)).2

/-- 一回の試行と照合する。達成できる可能性だけで済ませず、その回の達成を求める。 -/
def Channel.Matches (c : Channel w) (k : Nat) {fs : List Factor} {t : Persona.Trial fs}
    (o : Validation.Outcome t) : Prop :=
  (∃ r, c.Reaches k r ∧ r.persona = t.persona) ∧ ∃ u, o = .success u

variable {fs : List Factor} {t : Persona.Trial fs}

/-- 達成した人に届いていれば、広げた先にもその人はいる。 -/
theorem Channel.matches_of_success (u : t.Use) (hr : c.Reaches k r) (hp : r.persona = t.persona)
    (hle : k ≤ l) : c.Matches l (.success u) :=
  ⟨⟨r, hr.mono hle, hp⟩, u, rfl⟩

/-- 成功の記録を使っても、別のペルソナだけに届くなら合わない。 -/
theorem Channel.no_match (u : t.Use) (other : ∀ r, c.Reaches k r → r.persona ≠ t.persona) :
    ¬c.Matches k (.success u) := by
  rintro ⟨⟨r, hr, hp⟩, _⟩
  exact other r hr hp

/-- 検算。同じ人でも未達の記録では合わない。 -/
example (as : List Persona.Action) (tr : t.Trace as) (miss : ¬t.Achieved as) :
    ¬c.Matches k (.failure as tr miss) := by
  rintro ⟨_, _, h⟩
  cases h

end Knowledge.Promotion
