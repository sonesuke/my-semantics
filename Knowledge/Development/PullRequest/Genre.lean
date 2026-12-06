import Knowledge.Development.PullRequest.Approver
import Knowledge.Documentation.Document.Model

/-! # PRの文書の種類

PRの文書の側。承認者の問いに答える働きと、その並び。文書の知識（Documentation）を、開発のPRに当てはめる。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-! ## 働き -/

/-- 要約。このPRが何をするかを示す（タイトル）。新しい語を導入せずに言い切る。 -/
def PullRequest.Move.summary : Move where
  name := "要約"
  answers t := t = PullRequest.Approver.Question.summary
  style s := s.constructions.Assertive ∧ s.diction.NoNewWords

/-- 判断してほしいこと。承認するか（逸脱の理由を受け入れるかも含む）について、何に答えればよいかを示す。
新しい語を導入せず、はい／いいえで答えられる形で依頼する。 -/
def PullRequest.Move.decision : Move where
  name := "判断してほしいこと"
  answers t := t = PullRequest.Approver.Question.approval
  style s := s.constructions.Requesting ∧ s.constructions.YesNo ∧ s.diction.NoNewWords

/-- 範囲。承認したら何を受け入れるかの境界を示す。Issueが求めていること、そのうち引き受けたもの、
引き受けなかったもの、Issueになく足したものを、要件ごとの表で示す（出どころと、引き受けたかを列にする）。
表のセルは短く書き、補足は表の外に出す。具体的に書く。 -/
def PullRequest.Move.scope : Move where
  name := "範囲"
  answers t := t = PullRequest.Approver.Question.requested ∨ t = PullRequest.Approver.Question.covered ∨
    t = PullRequest.Approver.Question.uncovered ∨ t = PullRequest.Approver.Question.added
  style s := s.diction.Concrete ∧ s.format.Tabular ∧ s.format.ShortCells

/-- 変更。ファイルの変更の要点を、対象ごとの表で示す。表のセルは短く書き、補足は表の外に出す。
見積もりはソースの費用の基準なので、ここで示す。具体的に書く。 -/
def PullRequest.Move.change : Move where
  name := "変更"
  answers t := t = PullRequest.Approver.Question.change ∨ t = PullRequest.Approver.Question.estimate
  style s := s.diction.Concrete ∧ s.format.Tabular ∧ s.format.ShortCells

/-- 検証。正しいと信じてよい根拠を示す（CIの結果は書き写さない）。具体的に書き、証拠から確かめたことへのつながりを示す。確かめないといけない範囲（変更後の要件・振る舞い・ルール）を、確かめた・確かめないの状態つきで表に示す。
表のセルは短く書き、補足は表の外に出す。 -/
def PullRequest.Move.verification : Move where
  name := "検証"
  answers t := t = PullRequest.Approver.Question.verificationScope ∨ t = PullRequest.Approver.Question.verified ∨
    t = PullRequest.Approver.Question.unverified
  style s := s.diction.Concrete ∧ s.constructions.Connective ∧ s.format.Tabular ∧ s.format.ShortCells

/-- 逸脱の理由。既定路線から外れてよい理由を示す（範囲・確かめない部分・見積もりの超過・ブランチの決まり・写し・区域）。つながりを示し、理由を一つずつ箇条書きで書く。
逸脱がないPRもあるので、省いてよい。 -/
def PullRequest.Move.deviation : Move where
  name := "逸脱の理由"
  answers t := t = PullRequest.Approver.Question.rescopeReason ∨ t = PullRequest.Approver.Question.unverifiedReason ∨
    t = PullRequest.Approver.Question.overrunReason ∨ t = PullRequest.Approver.Question.branchDeviationReason ∨
    t = PullRequest.Approver.Question.copyReason
  style s := s.constructions.Connective ∧ s.format.Bulleted
  optional := true

/-! ## 種類 -/

/-- 番号で参照する。PRやIssueを `#123` のように番号で参照する言葉遣い。番号はリンクになる。
GitHubは、箇条書きの中の `#123` を、文の途中でも題に展開する。地の文と表の中の `#123` と、明示のリンク `[#123](URL)` は展開しない。
GitHubの上で書くPRの文書に固有の言葉遣いなので、文書の知識（Documentation）の側には置かない。 -/
opaque PullRequest.ReferencesByNumber : Diction → Prop

/-- 展開を使い分ける。箇条書きの中で、題を見せたい番号だけを `#123` と書いて展開させ、
文の途中で触れる番号は明示のリンク `[#123](URL)` にして展開させない言葉遣い。文の途中で題が展開されると、文が読めなくなるため。 -/
opaque PullRequest.ChoosesExpansion : Diction → Prop

/-- 番号に中身を添える。展開されない番号（表・地の文・明示のリンク）の横に、言葉で中身を書く言葉遣い。 -/
opaque PullRequest.AnnotatesNumbers : Diction → Prop

/-- 番号の中身が見える。番号で参照する節は、箇条書きで展開を使い分けるか、番号に中身を添える。
展開された題か、添えた言葉で、読者は番号が何を指すかを、リンクをたどらずに知る。 -/
def PullRequest.NumbersShown (s : Style) : Prop :=
  PullRequest.ReferencesByNumber s.diction →
    (s.format.Bulleted ∧ PullRequest.ChoosesExpansion s.diction) ∨ PullRequest.AnnotatesNumbers s.diction


/-- PRの文書の種類。レビュアーに、承認するかを判断してもらう文書。判断は承認するかしないかの二値なので、
承認したら何を受け入れたことになるかを、範囲・変更・検証で過不足なく書く。
判断してほしいことは要約の直後に置き、レビュアーが何を判断するために読むのかを先に知らせる。
逸脱の理由は逸脱があるときだけ、最後に置く。Issueと同じ語を使い、言い直さない。
全体に箇条書きを使って構造的に書く。PRやIssueを番号で参照する節は、番号の中身が見えるように書く（`PullRequest.NumbersShown`）。 -/
def PullRequest.genre : Genre where
  moves :=
    [PullRequest.Move.summary, PullRequest.Move.decision, PullRequest.Move.scope, PullRequest.Move.change,
      PullRequest.Move.verification, PullRequest.Move.deviation]
  style ss := Diction.NoRephrasing (ss.map (·.diction)) ∧ ∀ s ∈ ss, PullRequest.NumbersShown s

/-- PRの文書。PRの文書の種類の文書として出し、節の並びだけを決める。 -/
def PullRequest.document (sections : List Section) : Document :=
  ⟨PullRequest.genre, sections⟩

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

end Knowledge.Development
