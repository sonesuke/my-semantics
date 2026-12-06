import Knowledge.Development.PullRequest.Discard

/-! # 親の PR

親 Issue は、子の PR を親のブランチに集める。親の PR は、そのブランチを分かれ元に入れる PR で、
いつもの PR（leaf の Issue に応える `PullRequest`）とは形が違う。中身を承認するのは、それが生まれたブランチの PR で、一度だけ。
子のファイルの変更・見積もり・検証は子の PR で承認済みなので持たず、子の Issue ごとに承認された PR があることを求める。
このブランチで生まれた中身は、アップデートでの衝突の解消だけなので、親の PR は、解消を承認する。
子と承認された PR の表と、子の要件を外さない解消が、親の要件が満たされたことの証明になる。

親の PR は、出し元のブランチを名前で指す。ブランチの値は持たず、リポジトリから引く（`Repository.Sourced`）。
ブランチの履歴は、入れた親の PR を持つので、親の PR がブランチの値を持つと、循環するため。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification)

open Knowledge.Documentation

/-! ## 親の PR -/

/-- 親の PR。親 Issue に応えて、子の PR を集めたブランチを、入れ先（分かれ元）に入れる。応える Issue は、ブランチではなく親の PR が持つ。
ブランチは Issue に依存しないため。
出し元のブランチは、名前で指す。子と承認された PR の表・取り込んだ要件を外さない・衝突の解消・正しさは、
名前で引いたブランチについて成り立つことを、決まりとして求める（`ParentPullRequest.Fits`、`Repository.Sourced`）。
いつもの PR の作った時点の成果物が、入れ先との一致を決まり（`Repository.Based`）として求めるのと並ぶ。 -/
structure ParentPullRequest where
  issue : Issue                                      -- 応える親 Issue
  source : String                                    -- 出し元のブランチ（子の PR を集めたブランチ）。名前で指す
  target : String                                    -- 入れ先のブランチ
  covered : issue.Covered                            -- 子が親の要件を覆う
  leftovers : List Issue                             -- 取りこぼしの行き先（振り返りで見つかったものを引き受ける Issue）
  branchDeviations : List (PullRequest.BranchDeviation × Justification)  -- ブランチの逸脱と、その理由

/-- 親の PR の承認。人間が、親の PR を受け入れる判断。 -/
opaque ParentPullRequest.Approval : ParentPullRequest → Type

/-- 承認された親の PR。入れ先のブランチの履歴は、これを持つので、応えた親 Issue が分かる。 -/
abbrev ParentPullRequest.Approved := (p : ParentPullRequest) × ParentPullRequest.Approval p

/-! ## 選言としての PR -/

/-- PR。leaf の Issue に応えるいつもの PR か、親の Issue に応える親の PR か、ブランチを閉じる破棄の PR のどれか。
文書の種類と承認者の問いも、どの PR かで場合分けして定める。 -/
inductive AnyPullRequest where
  | leaf (p : PullRequest)            -- いつもの PR：ファイルの変更・見積もり・検証を持つ
  | parent (p : ParentPullRequest)    -- 親の PR：子と承認された PR の表と、取りこぼしの行き先を持つ
  | discard (p : DiscardPullRequest)  -- 破棄の PR：破棄の理由を持つ

/-- 応える Issue。破棄の PR は、Issue に応えない。 -/
def AnyPullRequest.issue? : AnyPullRequest → Option Issue
  | .leaf p => some p.issue
  | .parent p => some p.issue
  | .discard _ => none

/-- 出し元のブランチ -/
def AnyPullRequest.source : AnyPullRequest → String
  | .leaf p => p.source
  | .parent p => p.source
  | .discard p => p.source

/-- 入れ先のブランチ -/
def AnyPullRequest.target : AnyPullRequest → String
  | .leaf p => p.target
  | .parent p => p.target
  | .discard p => p.target

/-- 提案。いつもの PR と親の PR は取り込みを、破棄の PR は破棄を提案する。 -/
def AnyPullRequest.proposal : AnyPullRequest → PullRequest.Proposal
  | .leaf _ | .parent _ => .integrate
  | .discard _ => .discard

/-- 承認。どの PR かで場合分けする。 -/
def AnyPullRequest.Approval : AnyPullRequest → Type
  | .leaf p => PullRequest.Approval p
  | .parent p => ParentPullRequest.Approval p
  | .discard p => DiscardPullRequest.Approval p

/-- 承認された PR -/
abbrev AnyPullRequest.Approved := (p : AnyPullRequest) × AnyPullRequest.Approval p

/-- ブランチの逸脱と、その理由。どの PR も、自分が運ぶブランチの逸脱の理由を持つ。 -/
def AnyPullRequest.branchDeviations : AnyPullRequest → List (PullRequest.BranchDeviation × Justification)
  | .leaf p => p.body.branchDeviations
  | .parent p => p.branchDeviations
  | .discard p => p.branchDeviations

/-! ## 親の PR の承認者の問い

親の PR の承認者は、子の PR が承認した中身の正しさを判断し直さない。子が親を覆うかと、衝突の解消の妥当さと、
取りこぼしの行き先を判断する。 -/

/-- 子の Issue に、それぞれ承認された PR があるか（`ParentPullRequest.Fits.answers`） -/
def ParentPullRequest.Approver.Question.answers : Topic := ⟨"子の Issue に、それぞれ承認された PR があるか"⟩

/-- 子の Issue が、親の要件を覆っているか（`covered`） -/
def ParentPullRequest.Approver.Question.covered : Topic := ⟨"子の Issue が、親の要件を覆っているか"⟩

/-- 衝突の解消は、子の要件を外さず、成果物を正しく保つか（`ParentPullRequest.Fits.resolved`）。解消はこのブランチで生まれた中身なので、ここで承認する。 -/
def ParentPullRequest.Approver.Question.resolutions : Topic := ⟨"衝突の解消は、子の要件を外さず、成果物を正しく保つか"⟩

/-- 取りこぼしは何で、どこへ行くか（`leftovers`） -/
def ParentPullRequest.Approver.Question.leftovers : Topic := ⟨"取りこぼしは何で、どこへ行くか"⟩

/-- 振り返って、何を学んだか -/
def ParentPullRequest.Approver.Question.lessons : Topic := ⟨"振り返って、何を学んだか"⟩

/-- 親の PR の承認者の目的。承認するかを判断するために、要約・判断してほしいことと、親の PR の問いに答えが要る。
ブランチの逸脱があれば、その理由の問いが加わるので、親の PR に依存する。 -/
def ParentPullRequest.Approver.purpose (pp : ParentPullRequest) : Purpose where
  needs t := t = PullRequest.Approver.Question.summary ∨ t = PullRequest.Approver.Question.approval ∨
    t = ParentPullRequest.Approver.Question.answers ∨ t = ParentPullRequest.Approver.Question.covered ∨
    t = ParentPullRequest.Approver.Question.resolutions ∨
    t = ParentPullRequest.Approver.Question.leftovers ∨ t = ParentPullRequest.Approver.Question.lessons ∨
    (pp.branchDeviations ≠ [] ∧ t = PullRequest.Approver.Question.branchDeviationReason)

/-- 親の PR の承認者。子の中身の外れ方の理由の問いは持たず、ブランチの逸脱があるときだけ、その理由の問いが加わる。 -/
def ParentPullRequest.approver (pp : ParentPullRequest) : Role :=
  ⟨[ParentPullRequest.Approver.purpose pp], by simp⟩

/-- PR の承認者。どの PR かで場合分けする。いつもの PR の承認者は、開発者たちのゲートキーパーとして PR ごとに決まる。 -/
noncomputable def AnyPullRequest.approver (c : Developer) : AnyPullRequest → Role
  | .leaf p => PullRequest.approver c p
  | .parent p => ParentPullRequest.approver p
  | .discard p => DiscardPullRequest.approver p

/-! ## 親の PR の文書の種類 -/

/-- 番号に中身を添える。表の中の `#123` は GitHub が展開しないので、番号の横に中身を書く言葉遣い。 -/
opaque PullRequest.AnnotatesNumbers : Diction → Prop

/-- 範囲（親の PR）。子の Issue と承認された PR の表と、取りこぼしと行き先の表を示す。
表の中では番号が展開されないので、Issue にも PR にも中身を添える。 -/
def ParentPullRequest.Move.scope : Move where
  name := "範囲"
  answers t := t = ParentPullRequest.Approver.Question.answers ∨ t = ParentPullRequest.Approver.Question.covered ∨
    t = ParentPullRequest.Approver.Question.leftovers
  style s := s.diction.Concrete ∧ s.format.Tabular ∧ PullRequest.AnnotatesNumbers s.diction

/-- 衝突の解消。アップデートで解いた衝突ごとに、どの子の要件にかかわり、どう解いたかを表で示す。
アップデートがなければ解消もないので、省いてよい。 -/
def ParentPullRequest.Move.resolution : Move where
  name := "衝突の解消"
  answers t := t = ParentPullRequest.Approver.Question.resolutions
  style s := s.diction.Concrete ∧ s.format.Tabular ∧ PullRequest.AnnotatesNumbers s.diction
  optional := true

/-- 振り返り。親 Issue の子を進める中で起きたことと、学びを、一つずつ箇条書きで示す。 -/
def ParentPullRequest.Move.retrospective : Move where
  name := "振り返り"
  answers t := t = ParentPullRequest.Approver.Question.lessons
  style s := s.format.Bulleted

/-- 親の PR の文書の種類。いつもの PR より簡単で、変更・検証の働きを持たない。逸脱の理由は、ブランチの逸脱があるときだけ最後に置く。
根拠は検証ではなく、範囲の表と、衝突の解消にある。番号で参照するなら、箇条書きにするか、表で中身を添える。 -/
def ParentPullRequest.genre : Genre where
  moves :=
    [PullRequest.Move.summary, PullRequest.Move.decision, ParentPullRequest.Move.scope,
      ParentPullRequest.Move.resolution, ParentPullRequest.Move.retrospective, PullRequest.Move.deviation]
  style ss := Diction.NoRephrasing (ss.map (·.diction)) ∧
    ∀ s ∈ ss, PullRequest.ReferencesByNumber s.diction →
      s.format.Bulleted ∨ (s.format.Tabular ∧ PullRequest.AnnotatesNumbers s.diction)

/-- PR の文書の種類。どの PR かで場合分けする。 -/
def AnyPullRequest.genre : AnyPullRequest → Genre
  | .leaf _ => PullRequest.genre
  | .parent _ => ParentPullRequest.genre
  | .discard _ => DiscardPullRequest.genre

/-- 検算。親の PR の文書は、要約・判断してほしいこと・範囲・振り返りの順に並ぶ。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["要約", "判断してほしいこと", "範囲", "振り返り"]) :
    (⟨ParentPullRequest.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, ParentPullRequest.genre, h]; decide

/-- 検算。衝突を解いたなら、衝突の解消の節を、範囲と振り返りの間に置く。 -/
example (ss : List Section)
    (h : ss.map (·.heading) = ["要約", "判断してほしいこと", "範囲", "衝突の解消", "振り返り"]) :
    (⟨ParentPullRequest.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, ParentPullRequest.genre, h]; decide

/-- 検算。親の PR の文書に、検証の節は要らない。いつもの PR の文書では、検証の節は省けない。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["要約", "判断してほしいこと", "範囲", "検証"]) :
    ¬(⟨ParentPullRequest.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, ParentPullRequest.genre, h]; decide

end Knowledge.Development
