import Knowledge.Development.Repository.Branch

/-! # Repositoryのモデル

リポジトリは、ブランチの集まり。main もブランチの一つ（幹）である。ブランチへ入れるのも、ブランチを閉じるのも、PR の承認による。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Admits NoWorse Accepts)
open Knowledge.Documentation (Content)

/-- デプロイの記録。幹のどの時点（出来事の数）の断面を外に出したかと、外に出した断面を持つ。
断面を幹から求めず記録に持つのは、外に出したものが、あとで幹がどうなっても変わらない、外の事実だからである。
幹の時点の断面と一致することは、決まり（`Repository.DeployedFromMain`）で求める。分かれ元の時点の成果物を持つ `Branch.start` と同じ形。
外に出す範囲も持つ。範囲は入れ子の輪で、範囲 `k` のデプロイは、いちばん狭い輪 `0` から輪 `k` までの利用者に断面を出す。
段階的な公開も機能フラグも、狭い輪にだけ出すことと読み、フラグの実装は持たない。範囲の最大（全体）と環境の種類は、まだ持たない。 -/
structure Repository.Deployment where
  point : Nat         -- 外に出した幹の時点（幹の履歴の、先頭からの出来事の数）
  artifact : Artifact -- 外に出した断面
  scope : Nat         -- 外に出す範囲（大きいほど広い。0 がいちばん狭い）

/-- デプロイの承認。人間が、デプロイを外に出してよいと判断すること。外に出したものは戻らない（`Repository.exposed_rollback`）ので、
事後に見つけて手当てを求めても遅い。そこで、取り込みの承認（`PullRequest.Approval`）と同じく、型の段で持ち、
承認されたデプロイだけが記録に入るようにする。何を読んで判断するかは、デプロイの承認者（`Repository.Deployment.approver`）が定める。 -/
opaque Repository.Deployment.Approval : Repository.Deployment → Type

/-- 承認されたデプロイ -/
abbrev Repository.Deployment.Approved := (d : Repository.Deployment) × Repository.Deployment.Approval d

/-- リポジトリ状態。幹（main）と、幹でないブランチと、作られ閉じられていないすべての Issue と、作られたすべての PR と、承認の記録を持つ。
今の成果物も、Issue と PR の状態も持たず、履歴と承認から求める。状態を別に持つと、履歴と食い違い得るため。
Issue の本文と PR の文書の内容も持つ。文書の決まり（`Issue.Leaf.Describes`・`PullRequest.Describes`）を、
リポジトリの状態についての決まりとして書けるようにするため。内容は関数で持ち、どの Issue にも、どの PR にも、内容が一つだけある。PR の内容を承認された PR に限らないのは、
承認と内容を一つの型に結びつけると、ほかのフィールドと形がそろわないため。持つのは今の内容だけで、書き換えの履歴とコメントは持たない。
デプロイの記録も持つ。デプロイは、ブランチの出来事ではない。ブランチの成果物を変えず、幹は PR のマージ以外を持たない（`Branch.Protected`）ため。
リポジトリから外へ向かう出来事なので、リポジトリが持つ。デプロイの記録は、承認の記録と同じく、承認されたものの並びで持つ。 -/
structure Repository where
  main : Branch                              -- 幹
  branches : List Branch                     -- 幹でないブランチ
  issues : List Issue                        -- 作られ、閉じられていないすべてのIssue
  pullRequests : List AnyPullRequest         -- 作られたすべてのPR
  approvals : List AnyPullRequest.Approved   -- 承認の記録（古い順）
  parentBranches : List (Issue × String)     -- 親 Issue と親のブランチの対応（親の PR より前から持つ）
  issueContent : Issue → Content             -- Issue の本文の今の内容
  pullRequestContent : AnyPullRequest → Content  -- PR の文書の今の内容（承認された PR の分も含む）
  deployments : List Repository.Deployment.Approved  -- デプロイの記録（古い順。承認されたデプロイだけ）

/-- 外に出したデプロイの並び（古い順）。デプロイの記録から承認を外したもの。外に出したことと範囲の決まりは、承認によらず、
何をどこに出したかだけで読むため。 -/
def Repository.deployed (s : Repository) : List Repository.Deployment :=
  s.deployments.map (·.1)

/-- 名前でブランチを引く。幹も含める。 -/
def Repository.branch? (s : Repository) (name : String) : Option Branch :=
  (s.main :: s.branches).find? (·.name = name)

/-- 名前で引いたブランチを、`f` で変えたリポジトリ。 -/
def Repository.modify (s : Repository) (name : String) (f : Branch → Branch) : Repository :=
  if s.main.name = name then { s with main := f s.main }
  else { s with branches := s.branches.map fun b => if b.name = name then f b else b }

/-- ブランチを変えても、承認の記録は変わらない。 -/
@[simp] theorem Repository.approvals_modify (s : Repository) (name : String) (f : Branch → Branch) :
    (s.modify name f).approvals = s.approvals := by
  unfold Repository.modify; split <;> rfl

/-- ブランチを変えても、Issue の本文の内容は変わらない。 -/
@[simp] theorem Repository.issueContent_modify (s : Repository) (name : String) (f : Branch → Branch) :
    (s.modify name f).issueContent = s.issueContent := by
  unfold Repository.modify; split <;> rfl

/-- ブランチを変えても、PR の文書の内容は変わらない。 -/
@[simp] theorem Repository.pullRequestContent_modify (s : Repository) (name : String) (f : Branch → Branch) :
    (s.modify name f).pullRequestContent = s.pullRequestContent := by
  unfold Repository.modify; split <;> rfl

/-- ブランチを変えても、デプロイの記録は変わらない。 -/
@[simp] theorem Repository.deployments_modify (s : Repository) (name : String) (f : Branch → Branch) :
    (s.modify name f).deployments = s.deployments := by
  unfold Repository.modify; split <;> rfl

/-! ## 決まり -/

/-- 分かれ元から分かれている。幹でないブランチは、分かれ元のブランチがあり、その時点の成果物から分かれた。 -/
def Repository.Forked (s : Repository) (b : Branch) : Prop :=
  ∀ o, b.origin = some o → ∃ ob, s.branch? o.branch = some ob ∧ o.point ≤ ob.history.length ∧
    b.start = ob.artifactAt o.point

/-- PR の作った時点の成果物は、入れ先のその時点の成果物である。 -/
def Repository.Based (s : Repository) (p : PullRequest) : Prop :=
  ∃ tb, s.branch? p.target = some tb ∧ p.point ≤ tb.history.length ∧ p.base = tb.artifactAt p.point

/-- デプロイは幹から出す。どのデプロイの記録も、幹のある時点を指し、外に出した断面はその時点の幹の成果物である。
環境の種類を持たないので、外は一つで、幹以外のブランチから外に出すことはない。 -/
def Repository.DeployedFromMain (s : Repository) : Prop :=
  ∀ d ∈ s.deployed, d.point ≤ s.main.history.length ∧ d.artifact = s.main.artifactAt d.point

/-! ### 親の PR の出し元

親の PR は、出し元のブランチを名前で指す。子と承認された PR の表などは、名前で引いたブランチについて成り立つことを求める。 -/

/-- 親の PR が、出し元のブランチ `b` に合っている。子と承認された PR の表・取り込んだ要件を外さない・衝突の解消・正しさが、
`b` で成り立つ。子の中身は子の PR で承認済みなので、親の PR は、それを外していないか（`keeps`）だけを見る。
ブランチで生まれた中身である衝突の解消（`resolved`）は、親の PR が承認する。
子が親 Issue なら、その子には、いつもの PR ではなく、入れ子の親の PR が応える。表は、どちらも数える。 -/
structure ParentPullRequest.Fits (pp : ParentPullRequest) (b : Branch) : Prop where
  answers : ∀ c ∈ pp.issue.children,                 -- 子と承認された PR の表（いつもの PR も、入れ子の親の PR も数える）
    ∃ m ∈ b.incomings, m.issue = c ∧ m.Answers
  keeps : ∀ m ∈ b.incomings, m.Kept b.artifact       -- ブランチは、入れた中身を外さない
  resolved : b.ResolutionsSound                      -- 衝突の解消は、先に入った PR の要件を外さず、成果物を正しく保つ
  correct : b.artifact.Correct                       -- ブランチの成果物は正しい

/-- ブランチに入って子を解決したいつもの PR の子は、ブランチの成果物で済んでいる。PR が子の要件を取り込み、ブランチはそれを外さないため。 -/
theorem ParentPullRequest.done {pp : ParentPullRequest} {b : Branch} (h : pp.Fits b) :
    ∀ p ∈ b.merged, p.1.Resolves → p.1.issue.DoneAt b.artifact
      (fun i => ∃ q ∈ b.merged, q.1.issue = i ∧ q.1.Resolves) := by
  intro p hp hres
  refine ⟨?_, fun _ => ⟨p, hp, rfl, hres⟩⟩
  intro r hr
  apply h.keeps (.change p) (Branch.change_mem_incomings hp) r
  rw [hres.requirements_eq]
  exact p.1.issue.changeRequest.proposed_mem p.1.base.requirements r hr

/-- 表の子は、どれも、その要件がブランチの成果物で成り立つ。いつもの PR が応えた子は済んでいて、成果物が正しいため。
入れ子の親の PR が応えた子は、その要件をブランチが外さないため。 -/
theorem ParentPullRequest.children_hold {pp : ParentPullRequest} {b : Branch} (h : pp.Fits b) :
    ∀ c ∈ pp.issue.children, ∀ r ∈ c.requirements, r.Holds b.artifact := by
  intro c hc r hr
  obtain ⟨m, hm, hmi, ha⟩ := h.answers c hc
  subst hmi
  cases m with
  | change p =>
    have hp : p ∈ b.merged := by
      simp only [Branch.incomings, List.mem_filterMap] at hm
      obtain ⟨e, he, hem⟩ := hm
      simp only [Branch.merged, List.mem_filterMap]
      refine ⟨e, he, ?_⟩
      cases e <;> simp_all [Branch.Event.change?]
    exact h.correct.1 r ((ParentPullRequest.done h p hp ha).1 r hr)
  | parent q res => exact h.keeps _ hm r hr

/-- 親の PR が出し元のブランチに合っていれば、親の要件は、ブランチの成果物で成り立つ。子と承認された PR の表から、
どの子の要件も成り立ち、子が親を覆うため。子が親 Issue でも成り立つ。 -/
theorem ParentPullRequest.requirements_hold {pp : ParentPullRequest} {b : Branch} (h : pp.Fits b) :
    ∀ r ∈ pp.issue.requirements, r.Holds b.artifact :=
  pp.issue.requirements_hold_of_children pp.covered (ParentPullRequest.children_hold h)

/-- 親の PR の出し元は、名前で引いたリポジトリのブランチで、親の PR は、その今の姿に合っている。
いつもの PR の `Repository.Based` と並ぶ決まり。 -/
def Repository.Sourced (s : Repository) (pp : ParentPullRequest) : Prop :=
  ∃ sb, s.branch? pp.source = some sb ∧ pp.Fits sb

/-! ### 親のブランチ

親 Issue は、親のブランチ（短命の統合ブランチ）を一つ持ち、子の PR をそこに集め、親の PR で上へ入れる。
ブランチは Issue に依存しないので、対応はブランチの側には持たせない。親の PR は最後に作るので、それより前の子の PR の入れ先を決められない。
そのため、対応は、リポジトリが親の PR より前から持つ。 -/

/-- 親のブランチ。リポジトリが、親 Issue `i` と、名前 `name` のブランチを対応させている。 -/
def Repository.ParentBranch (s : Repository) (i : Issue) (name : String) : Prop :=
  (i, name) ∈ s.parentBranches

/-- 親 Issue と親のブランチが、一つずつ対応している。親 Issue 一つにブランチは一つ、ブランチ一つに親 Issue は一つ。
対応する Issue は子を持ち、ブランチはリポジトリにある短命の統合ブランチである。 -/
def Repository.Paired (s : Repository) : Prop :=
  (∀ i n n', s.ParentBranch i n → s.ParentBranch i n' → n = n') ∧
    (∀ i i' n, s.ParentBranch i n → s.ParentBranch i' n → i = i') ∧
    ∀ i n, s.ParentBranch i n → i.children ≠ [] ∧ ∃ b, s.branch? n = some b ∧ b.role = .shortIntegration

/-- 決まりに従う。幹は main 一つで、どのブランチも決まりに従い、分かれ元から分かれている。
いつもの PR は、入れ先のその時点の成果物から作られている。親の PR は、名前で引いた出し元のブランチに合っている。
親 Issue と親のブランチは一つずつ対応し、親の PR は、応える親 Issue に対応するブランチを出し元とする。
デプロイは幹から出す。 -/
def Repository.WellFormed : Repository → Prop :=
  Accepts fun s =>
    s.main.role = .trunk ∧ s.main.WellFormed ∧
      (∀ b ∈ s.branches, b.role ≠ .trunk ∧ b.WellFormed ∧ s.Forked b) ∧
      (∀ p, .leaf p ∈ s.pullRequests → s.Based p) ∧
      (∀ pp, .parent pp ∈ s.pullRequests → s.Sourced pp) ∧
      s.Paired ∧ (∀ pp, .parent pp ∈ s.pullRequests → s.ParentBranch pp.issue pp.source) ∧
      s.DeployedFromMain

/-! ## ブランチの逸脱

ブランチの決まりから外れる行為は、どれも、それを運ぶ PR の逸脱として理由を持つ。
release を main へ入れる、hotfix を develop へも入れる、といった行為は、分かれ元以外へ入れる逸脱になる。 -/

/-- PR が、ブランチの逸脱 `d` を運ぶ。分かれ元以外から取り込んだブランチは、そのブランチを上へ入れる PR が負う。 -/
def Repository.Carries (s : Repository) (p : AnyPullRequest) : PullRequest.BranchDeviation → Prop
  | .offOrigin => ∃ sb, s.branch? p.source = some sb ∧ sb.origin.map (·.branch) ≠ some p.target
  | .foreignUpdate => p.proposal = .integrate ∧ ∃ sb, s.branch? p.source = some sb ∧
      ∃ src n r, .update src n r ∈ sb.history ∧ sb.origin.map (·.branch) ≠ some src
  | .closesLongLived => p.proposal = .discard ∧ ∃ sb, s.branch? p.source = some sb ∧ sb.role.shortLived = false
  | .intoWork => p.proposal = .integrate ∧ ∃ tb, s.branch? p.target = some tb ∧ tb.role = .work
  | .offParent => ∃ P ∈ s.issues, ∃ c ∈ P.children, p.issue? = some c ∧ ¬s.ParentBranch P p.target

/-- 親のブランチを持たない親 Issue の子に応える PR は、親のブランチへ入れない逸脱を運ぶ。その理由は、子の PR が負う。 -/
theorem Repository.carries_offParent_of_unpaired {s : Repository} {P c : Issue} {p : AnyPullRequest}
    (hP : P ∈ s.issues) (hc : c ∈ P.children) (hi : p.issue? = some c) (hn : ∀ n, ¬s.ParentBranch P n) :
    s.Carries p .offParent :=
  ⟨P, hP, c, hc, hi, hn _⟩

/-- 子の Issue に応える PR は、親のブランチへ入れれば、親のブランチへ入れない逸脱を運ばない。
ブランチ一つに親 Issue は一つなので、その子のどの親についても、入れ先が親のブランチであるため。 -/
theorem Repository.not_carries_offParent {s : Repository} {p : AnyPullRequest}
    (h : ∀ P ∈ s.issues, ∀ c ∈ P.children, p.issue? = some c → s.ParentBranch P p.target) :
    ¬s.Carries p .offParent := by
  rintro ⟨P, hP, c, hc, hi, hn⟩
  exact hn (h P hP c hc hi)

/-- PR が応える Issue を子に持つ Issue がリポジトリになければ、その PR は、親のブランチへ入れない逸脱を運ばない。
リポジトリは今の Issue だけを持ち、書き換えや閉じた履歴を持たないので、数えるのは、いまリポジトリにある親 Issue の子に応える PR だけである。
割り直しで外れた子も、閉じた親 Issue の子も、ここに入る。 -/
theorem Repository.not_carries_offParent_of_parentless {s : Repository} {p : AnyPullRequest} {c : Issue}
    (hi : p.issue? = some c) (h : ∀ P ∈ s.issues, c ∉ P.children) : ¬s.Carries p .offParent := by
  rintro ⟨P, hP, c', hc', hi', _⟩
  rw [hi] at hi'
  cases hi'
  exact h P hP hc'

/-- 理由を持つ。どのブランチの逸脱も、PR が運ばないか、その PR が理由を持つ（逸脱の段）。 -/
def Repository.Justified (s : Repository) (p : AnyPullRequest) : Prop :=
  ∀ d, Admits (¬s.Carries p d) fun j => (d, j) ∈ p.branchDeviations

/-- 開いている PR は、どれも、運ぶブランチの逸脱の理由を持つ。承認者が、承認する前に理由を読めるようにするため。 -/
def Repository.BranchJustified (s : Repository) : Prop :=
  ∀ p ∈ s.pullRequests, ¬(p ∈ s.approvals.map (·.1)) → s.Justified p

/-- いつもの PR がブランチの逸脱を運び、その理由を持てば、PR の逸脱は空でない。そのため、PR の文書には逸脱の理由の節がある
（`PullRequest.Describes.deviation_mem`）。 -/
theorem Repository.Justified.deviations_ne_nil {s : Repository} {c : Developer} {p : PullRequest}
    {d : PullRequest.BranchDeviation} (h : s.Justified (.leaf p)) (hd : s.Carries (.leaf p) d) :
    p.deviations c ≠ [] := by
  intro he
  obtain ⟨j, hj⟩ := (h d).resolve_left (Classical.not_not.mpr hd)
  have hm : j ∈ p.deviations c := by
    simp only [PullRequest.deviations, List.mem_append, List.mem_map]
    exact .inl (.inl (.inr ⟨(d, j), hj, rfl⟩))
  rw [he] at hm
  cases hm

/-! ## 承認の実行 -/

/-- 承認された PR が入れ先に入れる中身。親の PR は、出し元のブランチを名前で引き、その今の成果物を添える。
破棄の PR は何も入れない。 -/
def Repository.incoming? (s : Repository) : AnyPullRequest.Approved → Option Branch.Incoming
  | ⟨.leaf p, a⟩ => some (.change ⟨p, a⟩)
  | ⟨.parent p, a⟩ => (s.branch? p.source).map fun b => .parent ⟨p, a⟩ b.artifact
  | ⟨.discard _, _⟩ => none

/-- 出し元に合う親の PR は、入れ先に、応えた親 Issue に答える中身（親の要件が成り立つ成果物）を入れる。
入れる成果物は、リポジトリから引いた出し元の今の成果物で、親の PR はそれに合っているため。
そのため、入れ先の親の PR の表は、この中身を、入れ子の子への答えとして数えられる。 -/
theorem Repository.Sourced.incoming {s : Repository} {pp : ParentPullRequest} (h : s.Sourced pp)
    (a : ParentPullRequest.Approval pp) :
    ∃ m, s.incoming? ⟨.parent pp, a⟩ = some m ∧ m.issue = pp.issue ∧ m.Answers := by
  obtain ⟨sb, hb, hf⟩ := h
  exact ⟨.parent ⟨pp, a⟩ sb.artifact, by simp [Repository.incoming?, hb], rfl,
    ParentPullRequest.requirements_hold hf⟩

/-- 上へ取り込まれた出し元。上への取り込みを積み、短命のブランチなら閉じる。 -/
def Branch.integrated (b : Branch) : Branch :=
  let b := b.record .integrate
  if b.role.shortLived then b.record .close else b

/-- 短命のブランチは、上へ取り込まれたら閉じる。長命のブランチは閉じない。 -/
theorem Branch.closed_integrated_iff (b : Branch) (hn : ¬b.Closed) :
    b.integrated.Closed ↔ b.role.shortLived = true := by
  cases h : b.role.shortLived <;>
    simp_all [Branch.integrated, Branch.record, Branch.Closed]

/-- 承認された PR を、提案どおりに実行したリポジトリ。承認を記録し、
取り込みなら入れ先に中身をマージして、出し元を上へ取り込む（短命なら閉じる）。破棄なら出し元を閉じる。 -/
def Repository.execute (s : Repository) (a : AnyPullRequest.Approved) : Repository :=
  let m? := s.incoming? a
  let s := { s with approvals := s.approvals ++ [a] }
  match m? with
  | some m => (s.modify a.1.target (·.record (.merge m))).modify a.1.source Branch.integrated
  | none => s.modify a.1.source (·.record .close)

/-- 承認を実行しても、Issue の本文の内容は変わらない。 -/
@[simp] theorem Repository.issueContent_execute (s : Repository) (a : AnyPullRequest.Approved) :
    (s.execute a).issueContent = s.issueContent := by
  unfold Repository.execute
  cases s.incoming? a <;> simp

/-- 承認を実行しても、PR の文書の内容は変わらない。承認された PR の内容は、承認の前に書いたものが残る。 -/
@[simp] theorem Repository.pullRequestContent_execute (s : Repository) (a : AnyPullRequest.Approved) :
    (s.execute a).pullRequestContent = s.pullRequestContent := by
  unfold Repository.execute
  cases s.incoming? a <;> simp

/-- 承認を実行しても、デプロイの記録は変わらない。取り込みは、外に出すことではない。 -/
@[simp] theorem Repository.deployments_execute (s : Repository) (a : AnyPullRequest.Approved) :
    (s.execute a).deployments = s.deployments := by
  unfold Repository.execute
  cases s.incoming? a <;> simp

/-! ## PR の一生

開いている・取り込まれた・破棄されたは、提案と承認から求める。 -/

/-- 承認された。承認の記録にある。 -/
def Repository.Approved (s : Repository) (p : AnyPullRequest) : Prop :=
  p ∈ s.approvals.map (·.1)

/-- 開いているPR。作られ、まだ承認されていない。 -/
def Repository.OpenPullRequest (s : Repository) (p : AnyPullRequest) : Prop :=
  p ∈ s.pullRequests ∧ ¬s.Approved p

/-- 取り込まれた。取り込みを提案し、承認された。 -/
def Repository.Integrated (s : Repository) (p : AnyPullRequest) : Prop :=
  s.Approved p ∧ p.proposal = .integrate

/-- 破棄された。破棄を提案し、承認された。 -/
def Repository.Discarded (s : Repository) (p : AnyPullRequest) : Prop :=
  s.Approved p ∧ p.proposal = .discard

/-- いつもの PR がマージされた。取り込まれた。 -/
def Repository.Merged (s : Repository) (p : PullRequest) : Prop :=
  s.Integrated (.leaf p)

/-- 承認された PR は、取り込まれたか、破棄されたかのどちらか。提案は二つしかないため。 -/
theorem Repository.integrated_or_discarded (s : Repository) {p : AnyPullRequest} (h : s.Approved p) :
    s.Integrated p ∨ s.Discarded p := by
  cases hp : p.proposal
  · exact .inl ⟨h, hp⟩
  · exact .inr ⟨h, hp⟩

/-- 実行すれば、その PR は承認されている。開いている PR ではなくなる。 -/
theorem Repository.approved_execute (s : Repository) (a : AnyPullRequest.Approved) :
    (s.execute a).Approved a.1 := by
  unfold Repository.execute
  cases s.incoming? a <;> simp [Repository.approvals_modify, Repository.Approved]

/-! ## main から求めるもの -/

/-- 今の成果物（main） -/
def Repository.artifact (s : Repository) : Artifact :=
  s.main.artifact

/-- 一貫している。main の履歴が一貫している（`Branch.Consistent`：どのいつもの PR も、その時点の成果物に適用可能である）。
条件の段で、破れば受け入れない。 -/
def Repository.Consistent : Repository → Prop :=
  Accepts fun s => s.main.Consistent

/-- 成果物 `a` から出来事を順に当てる間に、Issue `i` に応えて範囲を届けたいつもの PR をマージした。 -/
def Artifact.ResolvesAlong (a : Artifact) (i : Issue) : List Branch.Event → Prop
  | [] => False
  | e :: es => (∃ p, e = .merge (.change p) ∧ p.1.issue = i ∧ p.1.Applicable a ∧ p.1.Delivers) ∨
      (e.apply a).ResolvesAlong i es

/-- 解決された。次のどれか。
- main の履歴の中に、その時点の成果物で Issue に応えて範囲を届けたいつもの PR のマージがある。PR は承認されてマージされ、
  承認は範囲の変更を認めることでもあるので、範囲を変えていても解決とみなす。
- main に、親 Issue に答える親の PR が入った。
- 親のブランチを持たない（逸脱した）親 Issue は、子がすべて解決された。親の PR がないので、振り返りは抜ける。 -/
inductive Repository.Resolved (s : Repository) : Issue → Prop
  | change {i : Issue} :
      s.main.start.ResolvesAlong i s.main.history → s.Resolved i
  | parent {i : Issue} {pp : ParentPullRequest.Approved} {r : Artifact} :
      .parent pp r ∈ s.main.incomings → pp.1.issue = i → (Branch.Incoming.parent pp r).Answers → s.Resolved i
  | unpaired {i : Issue} :
      i.children ≠ [] → (∀ n, ¬s.ParentBranch i n) → (∀ c ∈ i.children, s.Resolved c) → s.Resolved i

/-- 親 Issue に答える親の PR が main に入れば、その親 Issue は解決された。出し元に合う親の PR を main へ入れると、
入れる中身は親 Issue に答えるので（`Repository.Sourced.incoming`）、この形で入る。 -/
theorem Repository.resolved_of_parent {s : Repository} {pp : ParentPullRequest.Approved} {r : Artifact}
    (hm : .parent pp r ∈ s.main.incomings) (ha : (Branch.Incoming.parent pp r).Answers) : s.Resolved pp.1.issue :=
  .parent hm rfl ha

/-- 親のブランチを持たない親 Issue は、どの子も解決されれば、解決された。 -/
theorem Repository.resolved_of_unpaired {s : Repository} {i : Issue} (hc : i.children ≠ [])
    (hn : ∀ n, ¬s.ParentBranch i n) (h : ∀ c ∈ i.children, s.Resolved c) : s.Resolved i :=
  .unpaired hc hn h

/-- 開いている Issue。リポジトリにあり、まだ解決されていない（`Repository.Resolved` でない）。 -/
def Repository.OpenIssue (s : Repository) (i : Issue) : Prop :=
  i ∈ s.issues ∧ ¬s.Resolved i

/-- リファクタリングの作業を取り込んだ記録。main か、対応する親のブランチの履歴で、
Issue に応えて解決した PR のマージを探す。承認だけでは、作業を取り込んだことにならない。 -/
def Repository.RefactoringMerged (s : Repository) (i : Issue) : Prop :=
  ∃ b, (b = s.main ∨ ∃ parent, i ∈ parent.children ∧ s.ParentBranch parent b.name ∧
    s.branch? b.name = some b) ∧ ∃ p ∈ b.merged, p.1.issue = i ∧ p.1.Resolves

/-! ## 費用 -/

/-- main にマージしたどのいつもの PR も見積もりが正確で見積もりを超えなければ、いつもの PR をマージした時点の成果物の費用は、
その PR の既定路線より大きくならない。main は PR の積み重ねなので、常に保たれる。 -/
theorem Repository.cost_le_default (c : Developer) (s : Repository)
    (h : ∀ p ∈ s.main.merged, p.1.EstimateAccurate c ∧ ¬p.1.OverEstimate c) :
    ∀ hs p es, s.main.history = hs ++ .merge (.change p) :: es →
      ∀ b, p.1.DefaultMinimalSource c b →
        NoWorse (Artifact.ruleSourceCost c) (s.main.start.replay (hs ++ [.merge (.change p)])) b := by
  intro hs p es he b hb
  rw [Artifact.replay_append_change]
  have hp : p ∈ s.main.merged := by
    simp only [Branch.merged, he, List.filterMap_append, List.filterMap_cons]
    simp [Branch.Event.change?]
  exact p.1.cost_le_default c (h p hp).1 (h p hp).2 b hb

end Knowledge.Development
