import Knowledge.Development.Issue.Model
import Knowledge.Development.PullRequest.Model

/-! # Issue の読者

Issue の読者の役割と、読者が答えを知りたい問い。文書の知識（Documentation）の役割を、開発の Issue に当てはめる。
leaf の Issue は、PR が応える作業の単位で、実装する人と PR の承認者が読む。親 Issue は、子に取りかかる人と進み具合を見る人が読む。
読者の役割は、leaf の Issue か親 Issue か（`Issue.Leaf`）で場合分けする。PR の承認者（`PullRequest/Approver.lean`）と並ぶ。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-! ## leaf の Issue の読者の問い

leaf の Issue の読者は、実装する人（PR の書き手。開発者 `Developer`）と、PR の承認者。
要件一つずつは、PR の承認者の問い（`PullRequest.Approver.Question.requested`）と同じ問いなので、新しい話題を作らず、それを使う。
PR の範囲の表の行は、この問いへの答え（`Issue.atoms`）になる。 -/

/-- 要するに、何を求めているのか（変更要件の一文の要約） -/
def Issue.Leaf.Reader.Question.summary : Topic := ⟨"要するに、何を求めているのか"⟩

/-- どうなれば満たしたと言えるのか。実装する人には終わりの基準、承認者には判断の基準になる。 -/
def Issue.Leaf.Reader.Question.done : Topic := ⟨"どうなれば満たしたと言えるのか"⟩

/-- どの設計ルールに従い、どれを変えるのか（変更要件の設計ルールの変え方 `Artifact.ChangeRequest.rules`） -/
def Issue.Leaf.Reader.Question.rules : Topic := ⟨"どの設計ルールに従い、どれを変えるのか"⟩

/-- なぜ求めるのか（変更要件の理由 `Artifact.ChangeRequest.justification`）。実装する人が範囲を変えるかを判断する拠り所であり、
承認者が要求の価値を判断する拠り所でもある。 -/
def Issue.Leaf.Reader.Question.why : Topic := ⟨"なぜ求めるのか"⟩

/-- 何が先に取り込まれていなければならないか（前提とする要件 `Issue.prerequisites` と、待つリファクタリング `Issue.waitsFor`）。実装する人が、いつ始められるかを知る拠り所。
親 Issue の子の順番の、辺の理由にもなる。 -/
def Issue.Leaf.Reader.Question.prerequisites : Topic := ⟨"何が先に取り込まれていなければならないか"⟩

/-- どこに触れてよいか（Issue の作業領域 `Issue.workArea`）。実装する人には、どこまで整えてよいかの境界、承認者には、PR が作業領域の外に触れたか
（`PullRequest.OutOfWorkArea`）を問う拠り所になる。前提と違い、どの Issue にもあるので、いつも問う。 -/
def Issue.Leaf.Reader.Question.workArea : Topic := ⟨"どこに触れてよいか"⟩

/-- 実装する人の目的。何を作れば終わりかと、どこまで整えてよいかを知り、PR を作る。前提があれば（`Issue.HasPrerequisites`）、何が先に取り込まれていなければならないかの
問いが加わるので、Issue に依存する（PR の承認者の目的が、逸脱があれば理由の問いが加わるので、PR に依存するのと並ぶ）。 -/
def Issue.Leaf.Reader.implementerPurpose (i : Issue) : Purpose where
  needs t := t = Issue.Leaf.Reader.Question.summary ∨ t = Issue.Leaf.Reader.Question.done ∨
    t = Issue.Leaf.Reader.Question.rules ∨ t = Issue.Leaf.Reader.Question.why ∨
    t = Issue.Leaf.Reader.Question.workArea ∨ (i.HasPrerequisites ∧ t = Issue.Leaf.Reader.Question.prerequisites)

/-- 承認者の目的。PR が応える Issue の要件一つずつと、満たしたかの判断の基準と、要求の価値と、触れてよい作業領域を知る。 -/
def Issue.Leaf.Reader.approverPurpose : Purpose where
  needs t := t = PullRequest.Approver.Question.requested ∨ t = Issue.Leaf.Reader.Question.done ∨
    t = Issue.Leaf.Reader.Question.why ∨ t = Issue.Leaf.Reader.Question.workArea

/-- leaf の Issue の読者の役割。実装する人と、PR の承認者の目的を持つ。 -/
def Issue.leafReader (i : Issue) : Role :=
  ⟨[Issue.Leaf.Reader.implementerPurpose i, Issue.Leaf.Reader.approverPurpose], by simp⟩

/-- 検算。要件一つずつ（PR の承認者の問い）は、leaf の Issue の読者が必要とする。 -/
example (i : Issue) : ∃ g ∈ (Issue.leafReader i).purposes, g.needs PullRequest.Approver.Question.requested :=
  ⟨Issue.Leaf.Reader.approverPurpose, by simp [Issue.leafReader], Or.inl rfl⟩

/-! ## 親 Issue の読者の問い

親 Issue の読者は、次に取りかかる子を選ぶ人と、進み具合を見る人、親の PR の承認者。
「今、どの子を始められるか」も読者の問いだが、それは状態なので、文書は答えない。読者は、子の順番（構造）と、
リポジトリの状態（GitHub の sub-issue の開閉と blocked by）から導く（`Issue.StartableAt`）。 -/

/-- なぜこの親 Issue があるのか（困りごと） -/
def Issue.Reader.Question.why : Topic := ⟨"なぜこの親 Issue があるのか"⟩

/-- 子の Issue は、それぞれ何を引き受けるか（`children`） -/
def Issue.Reader.Question.children : Topic := ⟨"子の Issue は、それぞれ何を引き受けるか"⟩

/-- この分け方で、なぜが解消すると言えるか（`Issue.Covered`） -/
def Issue.Reader.Question.split : Topic := ⟨"この分け方で、なぜが解消すると言えるか"⟩

/-- 何が何を待っているか（`Task.Precedes`） -/
def Issue.Reader.Question.order : Topic := ⟨"何が何を待っているか"⟩

/-- この親 Issue で扱わないことは何か -/
def Issue.Reader.Question.outOfScope : Topic := ⟨"この親 Issue で扱わないことは何か"⟩

/-- 親 Issue の読者の目的。子に取りかかり、進み具合を見るために、文書が答える問いに答えが要る。 -/
def Issue.Reader.purpose : Purpose where
  needs t := t = Issue.Reader.Question.why ∨ t = Issue.Reader.Question.children ∨
    t = Issue.Reader.Question.split ∨ t = Issue.Reader.Question.order

/-- 親 Issue の読者の役割 -/
def Issue.parentReader : Role :=
  ⟨[Issue.Reader.purpose], by simp⟩

/-! ## Issue の読者の場合分け -/

open Classical in
/-- Issue の読者の役割。leaf の Issue なら実装する人と承認者、親 Issue なら子に取りかかり進み具合を見る人。 -/
noncomputable def Issue.reader (i : Issue) : Role :=
  if i.Leaf then Issue.leafReader i else Issue.parentReader

/-- leaf の Issue の読者は、実装する人と承認者。 -/
theorem Issue.reader_of_leaf {i : Issue} (h : i.Leaf) : i.reader = Issue.leafReader i := by
  simp [Issue.reader, h]

/-- 親 Issue の読者は、親 Issue の読者の役割。 -/
theorem Issue.reader_of_not_leaf {i : Issue} (h : ¬i.Leaf) : i.reader = Issue.parentReader := by
  simp [Issue.reader, h]

end Knowledge.Development
