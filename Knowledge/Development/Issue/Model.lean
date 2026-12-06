import Knowledge.Development.Artifact.Model
import Knowledge.Development.Verification.Model
import Knowledge.DomainModeling.Model

/-! # Issueのモデル -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification Admits)

/-- Issue の種類。要求の Issue は、変更要件を持つ。リファクタリングの Issue は、なぜ（区域の読む費用が高いこと）だけを持ち、
変更要件を持たない。リファクタリングが目指すのは読む費用が下がることで、これは程度なので、要件（条件）にすると程度に線を引くことになる。
また、要件・振る舞い・ルールのどれも変えないので、変更要件の中身がない。 -/
inductive Issue.Kind where
  | request (changeRequest : Artifact.ChangeRequest)  -- 要求の Issue（変更要件）
  | refactoring (justification : Justification)       -- リファクタリングの Issue（なぜ）

/-- Issue。親子に分かれることがあり、子の Issue は、親の要件の一部を引き受ける。
前提とする要件は、作った時点の成果物が取り込んでいなければならない要件。子どうしの順番は、Issue どうしに直接張らず、
ここから導く。
区域は、Issue を書く人が渡す、触れてよい場所（地図の節の並び）。PR が整えるのは区域の中までで、区域の外に触れるなら理由が要る。 -/
structure Issue where
  kind : Issue.Kind                       -- 種類（要求の Issue なら変更要件、リファクタリングの Issue ならなぜ）
  prerequisites : List Requirement        -- 前提とする要件
  children : List Issue                   -- 子の Issue
  zone : InformationArchitecture.Map.Zone           -- 区域（触れてよい場所）
  formReason : Option Justification := none       -- 良い Issue の形から外れてよい理由（`Issue.FormJustified`）

/-- Issue の変更要件。要求の Issue なら、持っている変更要件。リファクタリングの Issue なら、何も変えない変更要件
（`Artifact.ChangeRequest.keep`）で、なぜだけを持つ。リファクタリングの縛り（要件・振る舞い・ルールを変えない）は、
この変更要件をそのまま当てることとして表れる。 -/
def Issue.changeRequest (i : Issue) : Artifact.ChangeRequest :=
  match i.kind with
  | .request cr => cr
  | .refactoring j => Artifact.ChangeRequest.keep j

/-- リファクタリングの Issue である。 -/
def Issue.Refactoring (i : Issue) : Prop :=
  ∃ j, i.kind = .refactoring j

/-- リファクタリングの Issue の変更要件は、何も変えない変更要件である。 -/
theorem Issue.changeRequest_of_refactoring {i : Issue} (h : i.Refactoring) :
    ∃ j, i.changeRequest = Artifact.ChangeRequest.keep j := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, by simp [Issue.changeRequest, hj]⟩

/-- リファクタリングの Issue は、何も提案しない。 -/
theorem Issue.proposed_of_refactoring {i : Issue} (h : i.Refactoring) : i.changeRequest.proposed = [] := by
  obtain ⟨j, hj⟩ := Issue.changeRequest_of_refactoring h
  rw [hj]; rfl

/-- Issue が提案する要件。変更要件の提案する要件。PR で取り込まれるまでは、提案された状態にある。 -/
def Issue.requirements (i : Issue) : List Requirement :=
  i.changeRequest.proposed

/-- Issue の要件一つずつ。提案する要件の葉の命題の並び。PR の範囲の表の行は、これになる。 -/
def Issue.atoms (i : Issue) : List Proposition :=
  (i.requirements.map Requirement.atoms).flatten

/-- 詰め終わった。どの葉の命題も、形式的に検証できる。良い Issue は、要件をここまで分けて並べる。
詰め終わった Issue なら、要件が一つずつ判断でき、PR を承認できる。 -/
def Issue.Refined (i : Issue) : Prop :=
  ∀ p ∈ i.atoms, p.Formal

/-- 葉の命題がすべて成り立てば、Issue が提案する要件はすべて成り立つ。要件はすべてのかつで分けたものなので、
要件が満たされたかは、葉の命題一つずつで判断できる。 -/
theorem Issue.requirements_hold_of_atoms (i : Issue) {a : Artifact} (h : ∀ p ∈ i.atoms, p.Holds a) :
    ∀ r ∈ i.requirements, r.Holds a := by
  intro r hr p hp
  exact h p (List.mem_flatten.mpr ⟨r.atoms, List.mem_map.mpr ⟨r, hr, rfl⟩, hp⟩)

/-! ## 親子 -/

/-- leaf の Issue。子を持たない。葉の要件を束ねたもので、作業の単位になり、PR はこれに応える。 -/
def Issue.Leaf (i : Issue) : Prop :=
  i.children = []

/-- 子が親の要件を覆う。親の要件一つずつは、どれも、いずれかの子の要件一つである。 -/
def Issue.Covered (i : Issue) : Prop :=
  ∀ p ∈ i.atoms, ∃ c ∈ i.children, p ∈ c.atoms

/-- 子が親の要件を覆っていれば、子の要件がすべて成り立つとき、親の要件もすべて成り立つ。 -/
theorem Issue.requirements_hold_of_children (i : Issue) (hc : i.Covered) {a : Artifact}
    (h : ∀ c ∈ i.children, ∀ r ∈ c.requirements, r.Holds a) : ∀ r ∈ i.requirements, r.Holds a := by
  apply i.requirements_hold_of_atoms
  intro p hp
  obtain ⟨c, hc, hpc⟩ := hc p hp
  simp only [Issue.atoms, List.mem_flatten, List.mem_map] at hpc
  obtain ⟨_, ⟨r, hr, rfl⟩, hpr⟩ := hpc
  exact h c hc r hr p hpr

/-! ## 順番と状態

順番は Issue どうしの要件で決まる構造、済んだ・Blocked は今の成果物に対して決まる状態。 -/

/-- 先に済んでいなければならない。`b` が前提とする要件を、`a` が提案している。 -/
def Issue.Precedes (a b : Issue) : Prop :=
  ∃ r ∈ b.prerequisites, r ∈ a.requirements

/-- 済んだ。提案する要件が、どれも成果物に取り込まれている。 -/
def Issue.DoneAt (i : Issue) (a : Artifact) : Prop :=
  ∀ r ∈ i.requirements, r ∈ a.requirements

/-- Blocked。前提とする要件のどれかが、成果物にまだ取り込まれていない。Issue だけでは決まらず、成果物に対して決まる。 -/
def Issue.BlockedAt (i : Issue) (a : Artifact) : Prop :=
  ∃ r ∈ i.prerequisites, r ∉ a.requirements

/-- 先に済んでいなければならない Issue の要件が、どれもまだ取り込まれていなければ、Blocked。 -/
theorem Issue.blockedAt_of_precedes {i j : Issue} {a : Artifact} (h : i.Precedes j)
    (hn : ∀ r ∈ i.requirements, r ∉ a.requirements) : j.BlockedAt a := by
  obtain ⟨r, hrj, hri⟩ := h
  exact ⟨r, hrj, hn r hri⟩

/-- 仕掛り可能。済んでおらず、leaf で、詰め終わっていて、Blocked でない。順番や並行して進められるかは、書かなくてもここから分かる。
なぜだけの Issue は、何を作ればよいかが決まっていないので、仕掛り可能ではない。 -/
def Issue.StartableAt (i : Issue) (a : Artifact) : Prop :=
  ¬i.DoneAt a ∧ i.Leaf ∧ i.Refined ∧ ¬i.BlockedAt a

/-! ## 良い親 Issue -/

/-- 進められる。済んでいない子があれば、その中に Blocked でない子がある。子の順番に循環がなく、前提が閉じていれば、成り立つ（`Issue.progressingAt_of_acyclic`）。 -/
def Issue.ProgressingAt (i : Issue) (a : Artifact) : Prop :=
  (∃ c ∈ i.children, ¬c.DoneAt a) → ∃ c ∈ i.children, ¬c.DoneAt a ∧ ¬c.BlockedAt a

/-- 子の順番に循環がない。子どうしの「先に済んでいなければならない」をたどっても、同じ子に戻らない。
子は有限なので、どの子から順番をさかのぼっても、いつか前のない子に行き着く（整礎）。 -/
def Issue.Acyclic (i : Issue) : Prop :=
  WellFounded fun a b => a ∈ i.children ∧ b ∈ i.children ∧ a.Precedes b

/-- 前提が閉じている。どの子の前提とする要件も、成果物に取り込まれているか、子のどれかが提案している。
親の外の Issue を待つ子がいない。 -/
def Issue.PrerequisitesClosed (i : Issue) (a : Artifact) : Prop :=
  ∀ c ∈ i.children, ∀ r ∈ c.prerequisites, r ∈ a.requirements ∨ ∃ c' ∈ i.children, r ∈ c'.requirements

/-- 子の順番に循環がなく、前提が閉じていれば、進められる。Blocked な子は、まだ済んでいない前の子を持つので、
順番をさかのぼると、循環がないかぎり、Blocked でない子に行き着く。 -/
theorem Issue.progressingAt_of_acyclic {i : Issue} {a : Artifact} (hw : i.Acyclic)
    (hp : i.PrerequisitesClosed a) : i.ProgressingAt a := by
  rintro ⟨c, hc, hnd⟩
  induction c using hw.induction with
  | _ c ih =>
    by_cases hb : c.BlockedAt a
    · obtain ⟨r, hr, hra⟩ := hb
      rcases hp c hc r hr with hin | ⟨c', hc', hrc'⟩
      · exact absurd hin hra
      · exact ih c' ⟨hc', hc, r, hr, hrc'⟩ hc' fun hd => hra (hd r hrc')
    · exact ⟨c, hc, hnd, hb⟩

/-- 良い親 Issue。子が親の要件を覆い、今の成果物で進められる。子の順番は、子の前提とする要件から導ける（`Issue.Precedes`）。
子の PR のマージや Issue の書き換えで成果物や Issue が変わっても、保たれるべき条件である。 -/
def Issue.HealthyAt (i : Issue) (a : Artifact) : Prop :=
  i.Covered ∧ i.ProgressingAt a

/-- 良い親 Issue で、子がどれも詰め終わった leaf なら、済んでいない子があるかぎり、仕掛り可能な子がある。 -/
theorem Issue.HealthyAt.exists_startable {i : Issue} {a : Artifact} (h : i.HealthyAt a)
    (hl : ∀ c ∈ i.children, c.Leaf) (hr : ∀ c ∈ i.children, c.Refined)
    (hu : ∃ c ∈ i.children, ¬c.DoneAt a) : ∃ c ∈ i.children, c.StartableAt a := by
  obtain ⟨c, hc, hd, hb⟩ := h.2 hu
  exact ⟨c, hc, hd, hl c hc, hr c hc, hb⟩

/-! ## 良い Issue の形

要求の Issue は、使う人から見た要求の言葉で要件を書き（縦に分ける）、一通りの実動作確認で確かめられる単位に束ねる。
これが良い Issue の既定の形で、PR が既定路線から外れるのに理由が要るのと同じく、Issue がこの形から外れるにも理由が要る
（逸脱＋理由の段）。外れてよい理由の代表は、設計ルールの変更や共通の土台のように、開発者たちの読む費用を下げることである。
リファクタリングの Issue は要件を持たない別の種類なので、この形を問わない。 -/

/-- 要求の言葉で書いている。要件一つずつの語が、どれも上のコンテキスト `upper`（要求の言葉）の語である。
層で横に分けると、要件が内部の振る舞いの言葉になり、満たしても困りごとがどう解消するかが見えない。 -/
def Issue.RequestWorded (upper : Knowledge.DomainModeling.Context) (i : Issue) : Prop :=
  ∀ p ∈ i.atoms, ∀ w ∈ p.words, w ∈ upper.words

/-- 束ねている。一つの実動作の証拠の並びで、要件一つずつがどれも確かめられる。実動作で一緒に確かめる単位が、そのまま
leaf の Issue の単位になる。PR を作る人には一度に作れ、承認する人には検証の表が短い。 -/
def Issue.Bundled (i : Issue) : Prop :=
  ∃ es : List Evidence, ∀ p ∈ i.atoms, Evidence.Exercises es p

/-- 良い Issue の形。要求の言葉で書き、束ねている。 -/
def Issue.GoodForm (upper : Knowledge.DomainModeling.Context) (i : Issue) : Prop :=
  i.RequestWorded upper ∧ i.Bundled

/-- 形について理由を持つ。リファクタリングの Issue でなければ、良い Issue の形を満たすか、外れてよい理由を持つ（逸脱の段）。 -/
def Issue.FormJustified (upper : Knowledge.DomainModeling.Context) (i : Issue) : Prop :=
  i.Refactoring ∨ Admits (i.GoodForm upper) (i.formReason = some ·)

/-- 良い Issue の形を満たす要求の Issue は、理由なしで形について理由を持つ。 -/
theorem Issue.formJustified_of_goodForm {upper : Knowledge.DomainModeling.Context} {i : Issue} (h : i.GoodForm upper) :
    i.FormJustified upper :=
  .inr (.inl h)

end Knowledge.Development
