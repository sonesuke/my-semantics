import Knowledge.Development.Justification.Deviation
import Knowledge.Documentation.Model

/-! # PRの文書

PRを、レビュアーが読む文書として書くときの種類。文書の知識（Documentation）を、開発のPRに当てはめる。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-! ## 話題

承認する人が答えを知りたい問い。PRのフィールドから立てる。 -/

/-- 要約。このPRは何をするのか（`title`） -/
def PullRequest.Topic.summary : Topic := ⟨"要約"⟩

/-- 承認するか（PRそのもの） -/
def PullRequest.Topic.approval : Topic := ⟨"承認するか"⟩

/-- 何を変えるのか（`scope` の変更要件） -/
def PullRequest.Topic.scope : Topic := ⟨"何を変えるのか"⟩

/-- 実装をどう変えたか（`base` から `implementations` への差） -/
def PullRequest.Topic.change : Topic := ⟨"実装をどう変えたか"⟩

/-- 費用の見積もり（`estimate`）。実装の理由が要るかどうかの基準。水増しを確かめられるよう、いつも伝える。 -/
def PullRequest.Topic.estimate : Topic := ⟨"費用の見積もり"⟩

/-- 振る舞いとルールを確かめたか（`verification` の確かめた部分） -/
def PullRequest.Topic.verification : Topic := ⟨"確かめたこと"⟩

/-- 外れてよい理由（範囲を変えた理由、確かめない理由、見積もりを超えたときの実装の理由） -/
def PullRequest.Topic.deviation : Topic := ⟨"外れてよい理由"⟩

/-! ## 働き -/

/-- 要約。このPRが何をするかを示す（タイトル）。新しい語を導入せずに言い切る。 -/
def PullRequest.Move.summary : Move where
  name := "要約"
  answers t := t = PullRequest.Topic.summary
  style s := s.constructions.Assertive ∧ s.diction.NoNewWords

/-- 判断してほしいこと。承認するか（逸脱の理由を受け入れるかも含む）について、何に答えればよいかを示す。
新しい語を導入せず、はい／いいえで答えられる形で依頼する。 -/
def PullRequest.Move.decision : Move where
  name := "判断してほしいこと"
  answers t := t = PullRequest.Topic.approval
  style s := s.constructions.Requesting ∧ s.constructions.YesNo ∧ s.diction.NoNewWords

/-- 範囲。承認したら何を受け入れるかの境界を示す（応えるIssueと、Issueから変えた点）。具体的に書く。 -/
def PullRequest.Move.scope : Move where
  name := "範囲"
  answers t := t = PullRequest.Topic.scope
  style s := s.diction.Concrete

/-- 変更。実装の変更の要点を示す。見積もりは実装の費用の基準なので、ここで示す。具体的に、箇条書きで書く。 -/
def PullRequest.Move.change : Move where
  name := "変更"
  answers t := t = PullRequest.Topic.change ∨ t = PullRequest.Topic.estimate
  style s := s.diction.Concrete ∧ s.format.Bulleted

/-- 検証。正しいと信じてよい根拠を示す（CIの結果は書き写さない）。具体的に書き、証拠から確かめたことへのつながりを示す。確かめたことと状態を表で示す。 -/
def PullRequest.Move.verification : Move where
  name := "検証"
  answers t := t = PullRequest.Topic.verification
  style s := s.diction.Concrete ∧ s.constructions.Connective ∧ s.format.Tabular

/-- 逸脱の理由。既定路線から外れてよい理由を示す（範囲・確かめない部分・見積もりの超過）。つながりを示す。
逸脱がないPRもあるので、省いてよい。 -/
def PullRequest.Move.deviation : Move where
  name := "逸脱の理由"
  answers t := t = PullRequest.Topic.deviation
  style s := s.constructions.Connective
  optional := true

/-! ## 種類 -/

/-- PRの文書の種類。レビュアーに、承認するかを判断してもらう文書。判断は承認するかしないかの二値なので、
承認したら何を受け入れたことになるかを、範囲・変更・検証で過不足なく書く。
判断してほしいことは要約の直後に置き、レビュアーが何を判断するために読むのかを先に知らせる。
逸脱の理由は逸脱があるときだけ、最後に置く。Issueと同じ語を使い、言い直さない。 -/
def PullRequest.genre : Genre where
  moves :=
    [PullRequest.Move.summary, PullRequest.Move.decision, PullRequest.Move.scope, PullRequest.Move.change,
      PullRequest.Move.verification, PullRequest.Move.deviation]
  style ss := Diction.NoRephrasing (ss.map (·.diction))

/-- PRの文書。PRの文書の種類の文書として出し、節の並びだけを決める。 -/
def PullRequest.document (sections : List Section) : Document :=
  ⟨PullRequest.genre, sections⟩

/-- PRの書き手。PRの文書の種類に従い、伝えたいことだけを決める。 -/
def PullRequest.writer (content : Content) : Writer :=
  ⟨content, PullRequest.genre⟩

/-- 検算。逸脱がなければ、逸脱の理由の節を省いてよい。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["要約", "判断してほしいこと", "範囲", "変更", "検証"]) :
    (PullRequest.document ss).Ordered := by
  simp only [Document.Ordered, PullRequest.document, PullRequest.genre, h]; decide

/-- 検算。検証の節は省けない。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["要約", "判断してほしいこと", "範囲", "変更"]) :
    ¬(PullRequest.document ss).Ordered := by
  simp only [Document.Ordered, PullRequest.document, PullRequest.genre, h]; decide

/-- 検算。判断は範囲より前に置く。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["要約", "範囲", "判断してほしいこと", "変更", "検証"]) :
    ¬(PullRequest.document ss).Ordered := by
  simp only [Document.Ordered, PullRequest.document, PullRequest.genre, h]; decide

/-! ## 文書がPRを表す -/

/-- PRの部分。文書で伝える事柄のもとになる。逸脱の理由は一つずつ伝えるので、理由ごとに分ける。 -/
inductive PullRequest.Part where
  | title                         -- タイトル
  | approval                      -- 承認を求めること
  | scope                         -- 範囲の変更要件
  | change                        -- 実装の変更（作った時点の成果物から変更後の実装への差）
  | estimate                      -- 見積もり
  | verification                  -- 検証の確かめた部分
  | deviation (j : Justification)  -- 逸脱の理由一つ

/-- `p.States x q` は「事柄 `q` が、PR `p` の部分 `x` を述べる」。どう書くかとは独立に決まる。
一つの部分を複数の事柄で述べてもよい。 -/
opaque PullRequest.States : PullRequest → PullRequest.Part → Point → Prop

/-- 部分の話題 -/
def PullRequest.Part.topic : PullRequest.Part → Topic
  | .title => PullRequest.Topic.summary
  | .approval => PullRequest.Topic.approval
  | .scope => PullRequest.Topic.scope
  | .change => PullRequest.Topic.change
  | .estimate => PullRequest.Topic.estimate
  | .verification => PullRequest.Topic.verification
  | .deviation _ => PullRequest.Topic.deviation

/-- 伝えるべき部分。逸脱は、承認で理由を読まなければならないものをすべて含む。 -/
noncomputable def PullRequest.parts (c : CognitiveCost) (p : PullRequest) : List PullRequest.Part :=
  [.title, .approval, .scope, .change, .estimate, .verification] ++ (p.deviations c).map .deviation

/-- 内容がPRを表す。伝えるべき部分のそれぞれを述べる事柄を含み、どの部分も述べない事柄を含まない。
事柄の話題は、それが述べる部分の話題である。内容を書き手が選ぶのでなく、PRから決まるようにし、
逸脱の理由を書かずに済ませられないようにする。内容を節にするのは書き手（意味を保つ、種類に従って書く）の仕事。 -/
structure PullRequest.Describes (c : CognitiveCost) (p : PullRequest) (content : Content) : Prop where
  complete : ∀ x ∈ p.parts c, ∃ q ∈ content.points,
    p.States x q ∧ q.topic = x.topic                             -- 部分ごとに、述べる事柄がある
  sound : ∀ q ∈ content.points, ∃ x ∈ p.parts c,
    p.States x q ∧ q.topic = x.topic                             -- どの事柄も、どれかの部分を述べる

/-- 逸脱があるPRを表す内容を、書き手が意味を保ち種類に従って節にした文書には、逸脱の理由の節がある。
種類では省いてよい節が、PRを表すことで必須になる。 -/
theorem PullRequest.Describes.deviation_mem {c : CognitiveCost} {p : PullRequest} {content : Content}
    {sections : List Section} (h : p.Describes c content)
    (hf : (PullRequest.writer content).Faithful (PullRequest.document sections))
    (hc : (PullRequest.writer content).Follows (PullRequest.document sections))
    (hd : p.deviations c ≠ []) :
    PullRequest.Move.deviation.name ∈ sections.map (·.heading) := by
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hd
  have hx : PullRequest.Part.deviation j ∈ p.parts c := by simp [PullRequest.parts, hj]
  obtain ⟨q, hq, _, htop⟩ := h.complete _ hx
  obtain ⟨s, hs, hqs⟩ := hf.1 q hq
  obtain ⟨m, ⟨hm, hname⟩, hp⟩ := hc.2.2.2.2 s hs q hqs
  simp only [htop, PullRequest.Part.topic] at hp
  simp only [PullRequest.document, PullRequest.genre, List.mem_cons, List.not_mem_nil, or_false] at hm
  refine List.mem_map.mpr ⟨s, hs, ?_⟩
  rw [← hname]
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl |
    simp [PullRequest.Move.summary, PullRequest.Move.decision, PullRequest.Move.scope,
      PullRequest.Move.change, PullRequest.Move.verification, PullRequest.Topic.summary, PullRequest.Topic.approval,
      PullRequest.Topic.scope, PullRequest.Topic.change, PullRequest.Topic.estimate, PullRequest.Topic.verification,
      PullRequest.Topic.deviation] at hp

/-! ## 承認者 -/

/-- 承認するかを判断する目的。PRの伝えるべき部分の話題に、答えが要る。
逸脱があれば「外れてよい理由」が加わるので、PRに依存する。 -/
noncomputable def PullRequest.approval (c : CognitiveCost) (p : PullRequest) : Purpose where
  needs t := ∃ x ∈ p.parts c, x.topic = t

/-- 承認者。PRの文書の読者の役割で、承認するかを判断する。 -/
noncomputable def PullRequest.approver (c : CognitiveCost) (p : PullRequest) : Role :=
  ⟨[PullRequest.approval c p], by simp⟩

/-- PRを表す内容を理解したモデルは、承認者の目的を果たせる。内容が伝えるべき部分ごとに、その話題に答える事柄を持つので、
それを理解すれば、承認者が必要とする話題を網羅する。 -/
theorem PullRequest.Describes.fulfilled {c : CognitiveCost} {p : PullRequest} {content : Content}
    (h : p.Describes c content) {K : MentalModel} (hu : K.Understands (PullRequest.writer content)) :
    (PullRequest.approver c p).Fulfilled K := by
  intro g hg t ht
  simp only [PullRequest.approver, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  obtain ⟨x, hx, rfl⟩ := ht
  obtain ⟨q, hq, _, htop⟩ := h.complete x hx
  exact ⟨q, hu q hq, htop⟩

/-- PRを表す内容を理解できる承認者は、目的を果たせる。読み終えたモデルが内容を理解していれば、
受け入れの条件の「目的を果たせる」が成り立つ。 -/
theorem PullRequest.Describes.fulfills {c : CognitiveCost} {p : PullRequest} {content : Content}
    {sections : List Section} (h : p.Describes c content) {R : Reader} (hr : R.role = PullRequest.approver c p)
    (hk : ∃ K, R.reads (PullRequest.document sections) K ∧ K.Understands (PullRequest.writer content)) :
    R.Fulfills (PullRequest.writer content) (PullRequest.document sections) := by
  obtain ⟨K, hrd, hu⟩ := hk
  exact ⟨K, hrd, hu, hr ▸ h.fulfilled hu⟩

end Knowledge.Development
