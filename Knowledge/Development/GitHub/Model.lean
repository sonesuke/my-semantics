import Knowledge.DomainModeling.Model
import Knowledge.Development.Repository.Model

/-! # このモデルと GitHub

このモデルと GitHub は、二つのコンテキストである。このモデルが上のコンテキストで、GitHub はそれを実現する下のコンテキスト。
その間は縦の境界で、宣言のブロックの見出し（名前と docstring）をこのモデルの言葉で、本文を GitHub の言葉で書く。
GitHub の側は、実現に要るところ（Issue の開閉、sub-issue、blocked by、ref、マージ先と `Closes`）だけを置く。
GitHub が実現しきれていないところは、定理として書く。 -/

namespace Knowledge.Development

open Knowledge.DomainModeling (Context)

/-! ## 二つのコンテキスト -/

/-- このモデルのコンテキスト。Issue・PR・ブランチ・解決された・済んだ・Blocked などの語を持つ。 -/
noncomputable opaque Context.model : Context

/-- GitHub のコンテキスト。Issue の開閉・sub-issue・blocked by・ref・マージ先・`Closes` などの語を持つ。 -/
noncomputable opaque Context.gitHub : Context

/-- ソースのブロックで、下が上を実現する。見出し（名前と型と docstring）を上の言葉で、中身（本文のコードとコメント）を下の言葉で書く。 -/
def Source.Block.Realizes (upper lower : Context) (b : Source.Block) : Prop :=
  upper.Realizes lower (·.heading.words) (·.content.words) b

/-! ## GitHub の言葉 -/

namespace GitHub

/-- GitHub の Issue。番号で指す。 -/
structure Issue where
  number : Nat           -- 番号
  closed : Bool          -- 閉じている
  subIssues : List Nat   -- sub-issue の番号
  blockedBy : List Nat   -- blocked by の相手の番号

/-- GitHub のリポジトリ。 -/
structure Repo where
  defaultBranch : String  -- 既定のブランチ
  refs : List String      -- ブランチ（ref の名前）
  issues : List Issue

/-- PR のマージ。 -/
structure Merge where
  base : String           -- マージ先のブランチ
  closes : List Nat       -- 本文の `Closes` が指す Issue の番号

/-- 番号 `n` の Issue が閉じている。 -/
def Repo.Closed (g : Repo) (n : Nat) : Prop :=
  ∃ i ∈ g.issues, i.number = n ∧ i.closed = true

/-- マージで閉じる Issue の番号。`Closes` は、既定のブランチへのマージでだけ効く。 -/
def Repo.closedBy (g : Repo) (m : Merge) : List Nat :=
  if m.base = g.defaultBranch then m.closes else []

/-! ## 縦の境界

見出しはこのモデルの言葉、本文は GitHub の言葉。 -/

/-- 構造化 Issue の子を、GitHub の sub-issue で表す。
`number` は、各 Issue に対応する GitHub の番号。sub-issue の表示順で Task の前提は定めない。 -/
def Repo.RepresentsChildren (g : Repo) (number : Development.Issue → Nat) (i : Development.Issue) : Prop :=
  ∃ parent ∈ g.issues, parent.number = number i ∧
    ∀ n, n ∈ parent.subIssues ↔ ∃ child ∈ i.children, number child = n

/-- 解決された（`Repository.Resolved`）。GitHub では、Issue が閉じている。 -/
def Resolved (g : Repo) (n : Nat) : Prop :=
  g.Closed n

/-- 子が済んだ（`Issue.DoneAt`）。GitHub では、親の Issue の sub-issue が閉じている。 -/
def ChildDone (g : Repo) (parent child : Nat) : Prop :=
  (∃ i ∈ g.issues, i.number = parent ∧ child ∈ i.subIssues) ∧ g.Closed child

/-- Blocked（`Issue.BlockedAt`）。GitHub では、blocked by の相手に、閉じていない Issue がある。 -/
def Blocked (g : Repo) (n : Nat) : Prop :=
  ∃ i ∈ g.issues, i.number = n ∧ ∃ m ∈ i.blockedBy, ¬g.Closed m

/-- ブランチ（`Branch`）。GitHub では、ref の名前。役割・分かれ元・出来事の履歴は、GitHub の側にはない。 -/
def Branch (g : Repo) (name : String) : Prop :=
  name ∈ g.refs

/-! ## 実現しきれていないところ -/

/-- 子の PR を親のブランチへ入れても、`Closes` では Issue が閉じない。親のブランチは既定のブランチではないので、
`Closes` が効かない。このモデルでは子は済んだ（`Issue.DoneAt`）ので、GitHub では手で閉じて、子が済んだ（`ChildDone`）を実現する。 -/
theorem Repo.closedBy_eq_nil {g : Repo} {m : Merge} (h : m.base ≠ g.defaultBranch) : g.closedBy m = [] := by
  simp [Repo.closedBy, h]

end GitHub

end Knowledge.Development
