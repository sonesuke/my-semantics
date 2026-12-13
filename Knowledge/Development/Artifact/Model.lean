import Knowledge.Discipline.Model
import Knowledge.Development.Requirement.Model
import Knowledge.Development.Actor.Genre
import Knowledge.Development.UseCase.Genre
import Knowledge.Development.Behavior.Genre
import Knowledge.Development.Constraint.Genre
import Knowledge.Development.Rule.Genre
import Knowledge.Development.UseCase.Model
import Knowledge.Development.Requirement.Genre
import Knowledge.Development.UseCase.Enrich
import Knowledge.Development.Behavior.Model
import Knowledge.Development.Constraint.Model
import Knowledge.Documentation.Model
import Knowledge.InformationArchitecture.Model
import Knowledge.DomainModeling.Model
import Knowledge.Development.Source.Model
import Knowledge.Development.Rule.Model

/-! # 成果物のモデル

成果物は、リポジトリの断面（ある時点のブランチの中身）として扱う。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Accepts Admits Justification)

open Knowledge.Documentation (Document)
open Knowledge.InformationArchitecture (Map)

/-! ## 成果物 -/

/-- 置き場所。断面のファイル（地図の葉）で、事実を置ける所。ドキュメント・ソース・それ以外のどれかである。 -/
inductive Place where
  | document (d : Document)  -- ドキュメント
  | source (s : Source)      -- ソース
  | other (o : Other)        -- それ以外

/-- 成果物。開発者が作り、保守するもの。ルール（`Rule`）を持つが、定めない。
断面は、ディレクトリとファイルの地図（`Map`）として持つ。地図の葉は置き場所（ドキュメント・ソース・それ以外のどれか）で、
ドキュメント・ソース・それ以外の並びは、地図の葉から求める（同じものを別々に持たない）。
決定論的に生成され、手を加えないもの（`flake.lock`、`package-lock.json` など）は含めない。生成の入力には断面の外（その時点の上流）を
含めてよい。手を加えないので保守の対象でなく、入力から求まるので事実の置き場所でもないため。 -/
structure Artifact where
  requirements : List Requirement  -- 取り込まれた要件（すべてのかつ。要素一つが取り込みの単位）
  behaviors : List Behavior        -- 振る舞い
  map : Map Place                  -- 断面の地図（葉はドキュメント・ソース・それ以外）
  refs : List String → List (List String)  -- 道 `p` の置き場所が参照する置き場所の道（Lean の import と md の `sources`）
  rules : List Rule                -- ルール
  useCases : List UseCase         -- ユースケース
  derivedFrom : Requirement → List Requirement.Basis  -- 要件の出どころ（振る舞いと制約）
  constraints : List Constraint    -- 制約
  ruleBasis : Rule → List Requirement  -- ルールを決めた要件
  ruleJudgment : Rule → Option Justification  -- なぜ、そのルールにしたかの判断

/-- 仕様。成果物のうち、ファイルでないもの。どうあるべきかを言い、どう作ったか（ファイル）とは分ける。
変更の Task は仕様を変え、リファクタリングは仕様を変えない（`PullRequest.Keeps`）。何が作業を変更にするかを
仕様の一か所で決めておくと、仕様に加わったものも、リファクタリングは変えないことになる。
仕様もファイルも断面にあり、変更要件・縛り・前提・作業領域のような作業の側のものは、作業とともに履歴に溶ける。 -/
structure Artifact.Spec where
  requirements : List Requirement  -- 取り込まれた要件
  behaviors : List Behavior        -- 振る舞い
  rules : List Rule                -- ルール
  useCases : List UseCase         -- ユースケース
  derivedFrom : Requirement → List Requirement.Basis  -- 要件の出どころ（振る舞いと制約）
  constraints : List Constraint    -- 制約
  ruleBasis : Rule → List Requirement  -- ルールを決めた要件
  ruleJudgment : Rule → Option Justification  -- なぜ、そのルールにしたかの判断

/-- 成果物の仕様。 -/
def Artifact.spec (a : Artifact) : Artifact.Spec :=
  ⟨a.requirements, a.behaviors, a.rules, a.useCases, a.derivedFrom, a.constraints, a.ruleBasis, a.ruleJudgment⟩

/-- 仕様が同じなら、仕様のどの部分も同じ。 -/
theorem Artifact.spec_eq_iff {a b : Artifact} :
    a.spec = b.spec ↔ a.requirements = b.requirements ∧ a.behaviors = b.behaviors ∧ a.rules = b.rules ∧
      a.useCases = b.useCases ∧ a.derivedFrom = b.derivedFrom ∧ a.constraints = b.constraints ∧
      a.ruleBasis = b.ruleBasis ∧ a.ruleJudgment = b.ruleJudgment := by
  simp [Artifact.spec]

/-! ## 仕様のつながり

基礎はユースケースと制約。振る舞いはユースケースから洗い出し、要件は振る舞いと制約から来て、ルールは要件から決まるか、判断だけで立つ。 -/

/-- 出どころが断面にある。振る舞いなら断面の振る舞いに、制約なら断面の制約にある。 -/
def Requirement.Basis.In (a : Artifact) : Requirement.Basis → Prop
  | .behavior b => b ∈ a.behaviors
  | .constraint c => c ∈ a.constraints

/-- 要件の出どころがある。どの要件も、断面にある振る舞いか制約を一つ以上指す（条件の段）。
要件の理由が、過去の Issue を読まずに断面で分かる。振る舞いから来る要件は、その振る舞いを使うユースケースまでたどれる。 -/
def Artifact.Derived : Artifact → Prop :=
  Accepts fun a => ∀ r ∈ a.requirements, ∃ b ∈ a.derivedFrom r, b.In a

/-- ルールの出どころが断面にある。ルールが出どころの要件を指すなら、それは取り込まれた要件である（条件の段）。
出どころを持たず、判断だけで立つルールもある（関数の入出力に Unit test を書く、など）。 -/
def Artifact.RulesGrounded : Artifact → Prop :=
  Accepts fun a => ∀ u ∈ a.rules, ∀ r ∈ a.ruleBasis u, r ∈ a.requirements

/-- ルールに判断がある。どのルールにも、なぜそのルールにしたかの判断がある（条件の段）。
判断は、今そのルールである理由で、いつ誰が決めたかの経緯ではない（経緯は Issue・PR が持つ）。 -/
def Artifact.RulesJudged : Artifact → Prop :=
  Accepts fun a => ∀ u ∈ a.rules, ∃ j, a.ruleJudgment u = some j

/-- 制約がルールに落ちている。どの制約にも、そこから来る要件があり、その要件を出どころに持つルールがある（条件の段）。
外の言葉で書かれた制約が、要件を通して、このリポジトリのルール（設計ルールか運用ルール）に落ちている。 -/
def Artifact.ConstraintsRuled : Artifact → Prop :=
  Accepts fun a => ∀ c ∈ a.constraints, ∃ r ∈ a.requirements, Requirement.Basis.constraint c ∈ a.derivedFrom r ∧
    ∃ u ∈ a.rules, r ∈ a.ruleBasis u

/-- システムの状態。断面のどの振る舞いも、因子の並び `fs` の上の操作である。 -/
def Artifact.StateOn (a : Artifact) (fs : List Factor) : Prop :=
  ∀ b ∈ a.behaviors, b.factors = fs

/-- 状態が一つ。断面の振る舞いは、どれも同じ因子の並び（システムの状態）の上の操作である（条件の段）。 -/
def Artifact.OneState : Artifact → Prop :=
  Accepts fun a => ∃ fs, a.StateOn fs

/-- 因子がユースケースから洗い出されている。システムの状態の因子は、どのユースケースが言及した因子も広げたものである（条件の段）。 -/
def Artifact.UseCasesEnriched : Artifact → Prop :=
  Accepts fun a => ∀ fs, a.StateOn fs → ∀ u ∈ a.useCases, Factor.Enriches u.factors fs

/-- ユースケースが振る舞いにある。どのユースケースの一歩にも、その名前の振る舞いが断面にある（条件の段）。 -/
def Artifact.UseCasesBehave : Artifact → Prop :=
  Accepts fun a => ∀ u ∈ a.useCases, ∀ s ∈ u.steps, ∃ b ∈ a.behaviors, b.name = s.name

/-- 振る舞いがユースケースから洗い出されている。どの振る舞いも、どれかのユースケースの一歩が、その名前で指す（条件の段）。
振る舞いから来る要件が、誰の何のためにあるかを、振る舞いを使うユースケースまでたどれる。 -/
def Artifact.BehaviorsUsed : Artifact → Prop :=
  Accepts fun a => ∀ b ∈ a.behaviors, ∃ u ∈ a.useCases, ∃ s ∈ u.steps, s.name = b.name

/-- ユースケースが振る舞いと噛み合う。どのユースケースも、システムの状態で、断面の振る舞いと噛み合う（条件の段）。
食い違うと、仕様が同じ使い方について二通りの終わりの状態を言うことになる。 -/
def Artifact.UseCasesCoherent : Artifact → Prop :=
  Accepts fun a => ∀ fs, a.StateOn fs → ∀ u ∈ a.useCases, u.Coherent fs a.behaviors

/-- 断面のユースケースの語。 -/
def Artifact.useCaseWords (a : Artifact) : List Documentation.Word :=
  a.useCases.flatMap UseCase.words

/-- 上のコンテキスト `upper` が、断面のユースケースの語でできている。要件を書く、使う人から見た言葉の出どころが、ユースケースであること。 -/
def Artifact.SpeaksUseCases (a : Artifact) (upper : DomainModeling.Context) : Prop :=
  ∀ w, w ∈ upper.words ↔ w ∈ a.useCaseWords

/-- 断面の置き場所の並び。地図の葉（ファイル）を、地図の順に並べる。 -/
def Artifact.places (a : Artifact) : List Place :=
  a.map.files

/-- ドキュメント。地図の葉のうち、ドキュメントであるもの。 -/
def Artifact.documents (a : Artifact) : List Document :=
  a.places.filterMap fun | .document d => some d | _ => none

/-- 置き場所がソースなら、そのソース。 -/
def Place.source? : Place → Option Source
  | .source s => some s
  | _ => none

/-- ソース。地図の葉のうち、ソースであるもの。 -/
def Artifact.sources (a : Artifact) : List Source :=
  a.places.filterMap Place.source?

/-- `u.ExpressedIn l` は「ルール `u` が、置き場所 `l` に表現されている」（運用ルールのドキュメントや IaC など）。 -/
opaque Rule.ExpressedIn : Rule → Place → Prop

/-- 運用ルールが表現されている。どの運用ルールも、断面の置き場所のどれかに表現されている（条件の段）。 -/
def Artifact.OperationsExpressed : Artifact → Prop :=
  Accepts fun a => ∀ u ∈ a.rules, u.kind = .operation → ∃ l ∈ a.places, u.ExpressedIn l

/-- 制約が成果物で充足されている。そこから来る要件があり、その要件を出どころに持つルールがあって、
設計ルールならどのソースも守るか理由を書き、運用ルールなら成果物に表現されている。実際に守られているか（監査）は問わない。 -/
def Constraint.FulfilledIn (c : Constraint) (a : Artifact) : Prop :=
  ∃ r ∈ a.requirements, Requirement.Basis.constraint c ∈ a.derivedFrom r ∧ ∃ u ∈ a.rules, r ∈ a.ruleBasis u ∧
    (u.kind = .design → ∀ s ∈ a.sources, Admits (u.ConformedBy s) (s.exemption u = some ·)) ∧
    (u.kind = .operation → ∃ l ∈ a.places, u.ExpressedIn l)

/-- それ以外。地図の葉のうち、ドキュメントでもソースでもないもの（人が書く設定、画像など）。 -/
def Artifact.others (a : Artifact) : List Other :=
  a.places.filterMap fun | .other o => some o | _ => none

/-- 実装全体。ソースのコードの並び。振る舞いは、これが実現する。 -/
def Artifact.code (a : Artifact) : List Implementation :=
  a.sources.flatMap Source.code

/-! ## 置き場所と事実 -/

opaque Fact.impl : NonemptyType

/-- 事実。断面のどこかに置かれる、一つの知識。 -/
abbrev Fact : Type := Fact.impl.type

instance : Nonempty Fact := Fact.impl.property

/-- `l.Has f` は「置き場所 `l` が、事実 `f` を持つ」。 -/
opaque Place.Has : Place → Fact → Prop

/-- 断面の置き場所は、成果物のドキュメント・ソース・それ以外のどれかである。 -/
theorem Artifact.mem_places (a : Artifact) (l : Place) :
    l ∈ a.places ↔
      (∃ d ∈ a.documents, l = .document d) ∨ (∃ s ∈ a.sources, l = .source s) ∨
        ∃ o ∈ a.others, l = .other o := by
  simp only [Artifact.documents, Artifact.sources, Artifact.others, List.mem_filterMap]
  constructor
  · intro h
    cases l with
    | document d => exact .inl ⟨d, ⟨_, h, rfl⟩, rfl⟩
    | source s => exact .inr (.inl ⟨s, ⟨_, h, rfl⟩, rfl⟩)
    | other o => exact .inr (.inr ⟨o, ⟨_, h, rfl⟩, rfl⟩)
  · rintro (⟨d, ⟨l', hl, he⟩, rfl⟩ | ⟨s, ⟨l', hl, he⟩, rfl⟩ | ⟨o, ⟨l', hl, he⟩, rfl⟩) <;>
      cases l' <;> simp_all [Place.source?]

/-! ## 抽象度

要件・ルールのようなどうあるべきかと、ソースのようなどう作ったかは、抽象度が違う。抽象度の高いものは、低いものをいくつも包み込む
（一つの要件を満たす実装は何通りもある）ので、抽象度の違うものが同じ事実になることはない。そこで、事実はどれか一つの抽象度に属するとし、
抽象度を事実の関数で持つ。 -/

/-- 事実の抽象度。大きいほど抽象的。 -/
opaque Fact.level : Fact → Nat

/-- 置き場所の抽象度。 -/
opaque Place.level : Place → Nat

/-- 抽象度が揃っている。断面のどの置き場所も、自分の抽象度の事実だけを持つ。
ドキュメントがソースを言い直すと、ドキュメントにソースの抽象度の事実が入り、揃わなくなる。 -/
def Artifact.Leveled (a : Artifact) : Prop :=
  ∀ l ∈ a.places, ∀ f, l.Has f → f.level = l.level

/-- 抽象度が揃った断面では、抽象度の違う二つの置き場所は、同じ事実を持たない。 -/
theorem Artifact.Leveled.not_has_of_level_ne {a : Artifact} (h : a.Leveled) {l m : Place}
    (hl : l ∈ a.places) (hm : m ∈ a.places) (hne : l.level ≠ m.level) (f : Fact) (hf : l.Has f) : ¬m.Has f :=
  fun hg => hne ((h l hl f hf).symm.trans (h m hm f hg))

/-- 抽象度が揃った断面で、ドキュメントの抽象度がソースより高ければ、二つは同じ事実を持たない。
ずれが起きても写しのずれではなく、正しさ（`Artifact.Correct`）や適合（`Artifact.Conforms`）の問題になる。 -/
theorem Artifact.Leveled.document_source {a : Artifact} (h : a.Leveled) {d : Document} {s : Source}
    (hd : d ∈ a.documents) (hs : s ∈ a.sources) (hlt : (Place.source s).level < (Place.document d).level)
    (f : Fact) (hf : (Place.document d).Has f) : ¬(Place.source s).Has f :=
  h.not_has_of_level_ne ((a.mem_places _).mpr (.inl ⟨d, hd, rfl⟩))
    ((a.mem_places _).mpr (.inr (.inl ⟨s, hs, rfl⟩))) (Nat.ne_of_gt hlt) f hf

/-! ## 断面を読む

Issue と PR は差分で、何をどう変えたかを持つ。ドキュメントは断面で、今どうなっているかを持つ。
差分だけが残っていると、今の仕様を知るには差分を全部積み上げ直すしかない。そこで、仕様はドキュメントに正本を持ち、
ドキュメントは今の断面だけを書く。経緯や決定の記録は、リポジトリの記録（Issue・PR）に任せる。 -/

/-- 仕様の項目。ドキュメントに正本を持つべきもの。 -/
inductive Artifact.Spec.Item where
  | actor (x : Actor)             -- アクター
  | useCase (u : UseCase)         -- ユースケース
  | behavior (b : Behavior)       -- 期待される振る舞い
  | requirement (r : Requirement) (b : Requirement.Basis)  -- 要件（出どころごと）
  | constraint (c : Constraint)   -- 制約
  | rule (u : Rule)               -- ルール

/-- 項目が言う事実。 -/
noncomputable opaque Artifact.Spec.Item.fact : Artifact.Spec.Item → Fact

/-- 断面のアクター。ユースケースの主体と、一歩を操作する者の種類。アクターは、ユースケースに語られることで断面にあるので、
成果物は別に持たない。 -/
def Artifact.actors (a : Artifact) : List Actor :=
  a.useCases.flatMap fun u => u.subject.actor :: u.steps.map (·.actor.actor)

/-- 断面のどのユースケースの主体も、断面のアクターのどれかの値である。 -/
theorem Artifact.subject_mem_actors {a : Artifact} {u : UseCase} (hu : u ∈ a.useCases) :
    ∃ x ∈ a.actors, u.subject.actor = x :=
  ⟨u.subject.actor, List.mem_flatMap.mpr ⟨u, hu, List.mem_cons_self⟩, rfl⟩

/-- 要件の出どころの項目。振る舞いか制約。 -/
def Requirement.Basis.item : Requirement.Basis → Artifact.Spec.Item
  | .behavior b => .behavior b
  | .constraint c => .constraint c

/-- 断面の仕様の項目（アクター・ユースケース・期待される振る舞い・要件・制約・ルール）。要件は、出どころごとに一つの項目とする。 -/
def Artifact.specItems (a : Artifact) : List Artifact.Spec.Item :=
  a.actors.map .actor ++ a.useCases.map .useCase ++ a.behaviors.map .behavior ++
    a.requirements.flatMap (fun r => (a.derivedFrom r).map (.requirement r)) ++ a.constraints.map .constraint ++ a.rules.map .rule

/-- 仕様がドキュメントで読める。仕様のどの項目も、断面のドキュメントのどれかが持つ（条件の段）。
過去の Issue と PR を読まなくても、今の仕様が分かる。 -/
def Artifact.SpecDocumented : Artifact → Prop :=
  Accepts fun a => ∀ x ∈ a.specItems, ∃ d ∈ a.documents, (Place.document d).Has x.fact

/-- `f.Historical` は「事実 `f` が、断面ではなく、断面の移り変わりについての事実である」（経緯や決定の記録）。 -/
opaque Fact.Historical : Fact → Prop

/-- ドキュメントは今の断面だけを書く。どのドキュメントも、経緯や決定の記録を持たない（条件の段）。
経緯は、リポジトリの記録（Issue・PR）が持つ。 -/
def Artifact.DocumentsCurrent : Artifact → Prop :=
  Accepts fun a => ∀ d ∈ a.documents, ∀ f, (Place.document d).Has f → ¬f.Historical

/-- 抽象度が揃い、仕様がドキュメントで読め、仕様の項目がどのソースより抽象度が高ければ、仕様の項目はどれも、
ドキュメントに正本があり、ソースには写しがない。ドキュメントとソースのずれは、写しのずれではなく、正しさや適合の問題になる。 -/
theorem Artifact.SpecDocumented.not_in_sources {a : Artifact} (hl : a.Leveled) (hd : a.SpecDocumented)
    (habove : ∀ x ∈ a.specItems, ∀ s ∈ a.sources, (Place.source s).level < x.fact.level) :
    ∀ x ∈ a.specItems, (∃ d ∈ a.documents, (Place.document d).Has x.fact) ∧
      ∀ s ∈ a.sources, ¬(Place.source s).Has x.fact := by
  intro x hx
  refine ⟨hd x hx, fun s hs hf => ?_⟩
  have he := hl _ ((a.mem_places _).mpr (.inr (.inl ⟨s, hs, rfl⟩))) _ hf
  exact absurd (habove x hx s hs) (by omega)

/-! ## 仕様のドキュメントの読者

仕様のドキュメントの読者の役割と、読者が答えを知りたい問い。文書の知識（Documentation）の役割を、断面の仕様に当てはめる。
読者は、過去の Issue と PR を読まずに、今の仕様を知りたい人である。実装する人（開発者）も、Issue を書く人（Requestor）も、この役割で読む。
仕様の項目は、どれも読者の問いのどれかに答える（`Artifact.Spec.Item.question`）。問いは、項目ごとに、その項目の節に置く。 -/

section
open Knowledge.Documentation

/-- 項目が答える問い。 -/
def Artifact.Spec.Item.question : Artifact.Spec.Item → Topic
  | .actor _ => Actor.Reader.Question.who
  | .useCase _ => UseCase.Reader.Question.scenario
  | .behavior _ => Behavior.Reader.Question.expected
  | .requirement _ _ => Requirement.Reader.Question.done
  | .constraint _ => Constraint.Reader.Question.constraint
  | .rule _ => Rule.Reader.Question.rule

/-- 仕様を読む人の目的。今の仕様を知るために、どの項目の問いにも答えが要る。期待される振る舞いについては因子と水準とガードに、
制約についてはその出所に、ルールについてはその出どころと判断にも答えが要る。 -/
def Artifact.Spec.Reader.purpose : Purpose where
  needs t := (∃ x : Artifact.Spec.Item, t = x.question) ∨ t = Behavior.Reader.Question.factors ∨
    t = Behavior.Reader.Question.guard ∨ t = Constraint.Reader.Question.origin ∨
    t = Rule.Reader.Question.ruleBasis ∨ t = Rule.Reader.Question.judgment

/-- 仕様のドキュメントの読者の役割 -/
def Artifact.Spec.reader : Role :=
  ⟨[Artifact.Spec.Reader.purpose], by simp⟩

/-! ## 仕様のドキュメントの種類

仕様の項目を、どの種類のドキュメントの、どの節に書くかを定める。種類ごとの働きと並びは、項目ごとに、その項目の節に置く。
文書の知識（Documentation）を、断面の仕様に当てはめる。Issue と PR の文書の種類（`Issue.genre`・`AnyPullRequest.genre`）と並ぶ。
種類は、アクター・期待される振る舞い・ユースケース・制約・ルールの五つ。要件は、その出どころ（振る舞いか制約）のドキュメントに書く。
読者は、項目の種類から、どのドキュメントのどの節を読めばよいかが分かる。 -/

/-- 仕様のドキュメントの種類の別。 -/
inductive Artifact.Spec.Kind where
  | actor       -- アクター
  | behavior    -- 期待される振る舞い
  | useCase     -- ユースケース
  | constraint  -- 制約
  | rule        -- ルール
  deriving DecidableEq

/-- 項目を書くドキュメントの種類の別。要件は、出どころの種類のドキュメントに書く。 -/
def Artifact.Spec.Item.kind : Artifact.Spec.Item → Artifact.Spec.Kind
  | .actor _ => .actor
  | .behavior _ | .requirement _ (.behavior _) => .behavior
  | .useCase _ => .useCase
  | .requirement _ (.constraint _) => .constraint
  | .constraint _ => .constraint
  | .rule _ => .rule

/-- 仕様のドキュメントの種類。種類の別ごとに、その項目の節が定める種類を引く。
どの種類も、Issue と PR と同じく、節をまたいで同じ語を使い、言い直さない。 -/
def Artifact.Spec.Kind.genre : Artifact.Spec.Kind → Genre
  | .actor => Actor.genre
  | .behavior => Behavior.genre
  | .useCase => UseCase.genre
  | .constraint => Constraint.genre
  | .rule => Rule.genre

/-- どの項目にも、その種類のドキュメントに、項目の問いに答える働きがある。 -/
theorem Artifact.Spec.Item.question_answered (x : Artifact.Spec.Item) :
    ∃ m ∈ x.kind.genre.moves, m.answers x.question := by
  rcases x with _ | _ | _ | ⟨_, _ | _⟩ | _ | _ <;> simp [Artifact.Spec.Item.kind, Artifact.Spec.Kind.genre, Artifact.Spec.Item.question,
    Actor.genre, Behavior.genre, UseCase.genre, Constraint.genre, Rule.genre,
    Actor.Move.actor, Requirement.Move.requirements,
    Behavior.Move.factors, Behavior.Move.guard, Behavior.Move.expected, UseCase.Move.scenario,
    Constraint.Move.constraint, Constraint.Move.origin, Rule.Move.rule, Rule.Move.ruleBasis]

/-- `x.StatedIn s` は「節 `s` が、仕様の項目 `x` を述べている」。 -/
opaque Artifact.Spec.Item.StatedIn : Artifact.Spec.Item → Section → Prop

/-- 種類 `k` のドキュメントに、種類 `k'` の項目を書ける。同じ種類のとき。
ユースケースのドキュメントも、期待される振る舞いは書かず、名前で参照する。 -/
def Artifact.Spec.Kind.Holds (k k' : Artifact.Spec.Kind) : Prop :=
  k = k'

/-- 項目が、ドキュメントの然るべき節に書かれている。ドキュメントが項目を書ける種類のもので、項目の事実を持ち、
項目の問いに答える働きの節が、項目を述べている。 -/
def Artifact.Spec.Item.PlacedIn (x : Artifact.Spec.Item) (d : Document) : Prop :=
  (∃ k : Artifact.Spec.Kind, d.genre = k.genre ∧ k.Holds x.kind) ∧ (Place.document d).Has x.fact ∧
    ∃ s ∈ d.sections, ∃ m, s.Indicates d.genre m ∧ m.answers x.question ∧ x.StatedIn s

/-- 仕様が、種類ごとのドキュメントで読める（条件の段）。仕様のどの項目も、断面のドキュメントのどれかの、然るべき節に書かれている。
どの要件も、断面にある出どころの一つと、同じドキュメントに書かれている。
読者は、項目の種類から、どのドキュメントのどの節を読めばよいかが分かる。 -/
def Artifact.SpecInGenres : Artifact → Prop :=
  Accepts fun a => (∀ x ∈ a.specItems, ∃ d ∈ a.documents, x.PlacedIn d) ∧
    ∀ r ∈ a.requirements, ∃ b ∈ a.derivedFrom r, b.In a ∧
      ∃ d ∈ a.documents, (Artifact.Spec.Item.requirement r b).PlacedIn d ∧ b.item.PlacedIn d

/-- 仕様が種類ごとのドキュメントで読めれば、仕様はドキュメントで読める。 -/
theorem Artifact.SpecInGenres.specDocumented {a : Artifact} (h : a.SpecInGenres) : a.SpecDocumented :=
  fun x hx => (h.1 x hx).imp fun _ ⟨hd, hp⟩ => ⟨hd, hp.2.1⟩

/-- 仕様が種類ごとのドキュメントで読めれば、どの要件も断面の出どころを持つ。 -/
theorem Artifact.SpecInGenres.derived {a : Artifact} (h : a.SpecInGenres) : a.Derived :=
  fun r hr => (h.2 r hr).imp fun _ ⟨hn, hm, _⟩ => ⟨hn, hm⟩

end

section
open Knowledge.Documentation

/-! ## 仕様のドキュメントの参照

仕様のドキュメントは、互いを参照する。ユースケースにはアクターが登場して振る舞いを当て、ルールは出どころの要件を指す。
参照は依存の順に沿って下へだけ向け、名前で指すだけで、参照先の事実を書き写さない。逆向きの参照や循環が入らず、
どの項目も正本が一つになる（`Artifact.SingleSource`）。 -/

/-- 依存の順の段。アクターがいちばん下で、期待される振る舞い・制約がその上、振る舞いを名前で指すユースケースがさらに上、
ルールがいちばん上。同じ段のものは、互いを参照しない。 -/
def Artifact.Spec.Kind.rank : Artifact.Spec.Kind → Nat
  | .actor => 0
  | .behavior | .constraint => 1
  | .useCase => 2
  | .rule => 3

/-- `y.ReferredBy d` は「仕様の項目 `y` が、ドキュメント `d` から名前で参照されている」。 -/
opaque Artifact.Spec.Item.ReferredBy : Artifact.Spec.Item → Document → Prop

/-- 項目 `x` を書いたドキュメントが、項目 `y` を参照する。 -/
def Artifact.Spec.Item.RefersTo (a : Artifact) (x y : Artifact.Spec.Item) : Prop :=
  ∃ d ∈ a.documents, x.PlacedIn d ∧ y.ReferredBy d

/-- 仕様のドキュメントは、下の項目を名前で参照する（条件の段）。項目を書いたドキュメントが参照するのは、
依存の順でその項目より下の項目だけで、参照先の事実を持たず（写しを作らず）、参照先は断面の項目で、断面のドキュメントに書かれている（参照が切れていない）。 -/
def Artifact.SpecReferencesDown : Artifact → Prop :=
  Accepts fun a => ∀ x ∈ a.specItems, ∀ d ∈ a.documents, x.PlacedIn d → ∀ y : Artifact.Spec.Item, y.ReferredBy d →
    y.kind.rank < x.kind.rank ∧ ¬(Place.document d).Has y.fact ∧ y ∈ a.specItems ∧ ∃ d' ∈ a.documents, y.PlacedIn d'

/-- 下へだけ参照する断面では、参照先の項目は、参照元の項目より下の段にある。 -/
theorem Artifact.SpecReferencesDown.rank_lt {a : Artifact} (h : a.SpecReferencesDown) {x y : Artifact.Spec.Item}
    (hx : x ∈ a.specItems) (hr : Artifact.Spec.Item.RefersTo a x y) : y.kind.rank < x.kind.rank := by
  obtain ⟨d, hd, hp, hy⟩ := hr
  exact (h x hx d hd hp y hy).1

/-- 下へだけ参照する断面では、ユースケースのドキュメントは、ルールを参照しない。 -/
theorem Artifact.SpecReferencesDown.useCase_not_rule {a : Artifact} (h : a.SpecReferencesDown)
    {x y : Artifact.Spec.Item} (hx : x ∈ a.specItems) (hk : x.kind = .useCase)
    (hr : Artifact.Spec.Item.RefersTo a x y) : y.kind ≠ .rule := by
  intro hy
  have := h.rank_lt hx hr
  rw [hk, hy] at this
  exact absurd this (by decide)

/-- 下へだけ参照する断面では、ルールでない項目を書いたドキュメント（期待される振る舞いやユースケースなど）は、ルールを参照しない。 -/
theorem Artifact.SpecReferencesDown.not_rule {a : Artifact} (h : a.SpecReferencesDown)
    {x y : Artifact.Spec.Item} (hx : x ∈ a.specItems) (hk : x.kind ≠ .rule)
    (hr : Artifact.Spec.Item.RefersTo a x y) : y.kind ≠ .rule := by
  intro hy
  have hlt := h.rank_lt hx hr
  rw [hy] at hlt
  cases hxk : x.kind <;> simp [hxk, Artifact.Spec.Kind.rank] at hlt hk

/-- 下へだけ参照する断面では、参照先も断面の項目である。 -/
theorem Artifact.SpecReferencesDown.mem {a : Artifact} (h : a.SpecReferencesDown) {x y : Artifact.Spec.Item}
    (hx : x ∈ a.specItems) (hr : Artifact.Spec.Item.RefersTo a x y) : y ∈ a.specItems := by
  obtain ⟨d, hd, hp, hy⟩ := hr
  exact (h x hx d hd hp y hy).2.2.1

/-- 下へだけ参照する断面では、参照をたどっても元の項目に戻らない（循環がない）。参照先も断面の項目なので、段が下がり続ける。 -/
theorem Artifact.SpecReferencesDown.acyclic {a : Artifact} (h : a.SpecReferencesDown) {x : Artifact.Spec.Item}
    (hx : x ∈ a.specItems) : ¬Relation.TransGen (Artifact.Spec.Item.RefersTo a) x x := by
  have key : ∀ y z, Relation.TransGen (Artifact.Spec.Item.RefersTo a) y z → y ∈ a.specItems →
      z ∈ a.specItems ∧ z.kind.rank < y.kind.rank := by
    intro y z hyz
    induction hyz with
    | single hr => exact fun hy => ⟨h.mem hy hr, h.rank_lt hy hr⟩
    | tail _ hr ih =>
      intro hy
      obtain ⟨hb, hlt⟩ := ih hy
      exact ⟨h.mem hb hr, Nat.lt_trans (h.rank_lt hb hr) hlt⟩
  exact fun hc => Nat.lt_irrefl _ (key x x hc hx).2

/-- 下へだけ参照する断面では、参照するドキュメントは、参照先の項目の事実を持たない（写しにならない）。 -/
theorem Artifact.SpecReferencesDown.not_copy {a : Artifact} (h : a.SpecReferencesDown)
    {x y : Artifact.Spec.Item} (hx : x ∈ a.specItems) {d : Document} (hd : d ∈ a.documents)
    (hp : x.PlacedIn d) (hy : y.ReferredBy d) : ¬(Place.document d).Has y.fact :=
  (h x hx d hd hp y hy).2.1

end

end Knowledge.Development
