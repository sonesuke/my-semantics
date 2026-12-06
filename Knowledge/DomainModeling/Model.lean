import Knowledge.Discipline.Model
import Knowledge.Documentation.Model

/-! # ドメインモデリングのモデル

ドメインモデリングは、人と人、人と機械が同じ言葉で話すためにある。ここでは、言葉を揃える規則が及ぶ範囲（コンテキスト）と、
コンテキストの間の境界を定める。コンテキストの中では言葉を揃え、コンテキストをまたぐと言葉が違ってよい代わりに、翻訳が要る。

語と概念は分けない。語にコンテキストを付けるだけで、一つのコンテキストの中で一つの語が二つの意味を持つこと（同音異義）は表せなくなる。 -/

namespace Knowledge.DomainModeling

open Knowledge.Discipline (Typed NoWorse)

open Knowledge.Documentation (Word Diction Section Document Reader)
open Knowledge.InformationArchitecture (Block)

/-! ## コンテキスト -/

/-- `Context` の中身。中身は置かず、空でない型であることだけを持つ。 -/
opaque Context.impl : NonemptyType

/-- コンテキスト。言葉を揃える規則が及ぶ範囲。同じ語でも、コンテキストが違えば別のものを指してよい
（Git の「ブランチ」は ref を指し、このモデルの「ブランチ」は役割・分かれ元・出来事の履歴を持つ）。 -/
abbrev Context : Type := Context.impl.type

/-- `Context` は空でない。 -/
instance : Nonempty Context := Context.impl.property

/-- コンテキストの語。 -/
opaque Context.words : Context → List Word

/-- コンテキストを付けた語。コンテキストと、そのコンテキストの語の組で、コンテキストの語しか表せない（型の段）。
意味はこの組について決まるので、一つのコンテキストの中で、一つの語は一つの意味しか持てない（`Term.ext'`）。
同音異義に気づいたら、語を改めるか、コンテキストを分ける。 -/
abbrev Term : Type := Typed fun (p : Context × Word) => p.2 ∈ p.1.words

/-- コンテキストと語が同じなら、同じコンテキストを付けた語である。同音異義は表せない。 -/
theorem Term.ext' {t t' : Term} (hc : t.val.1 = t'.val.1) (hw : t.val.2 = t'.val.2) : t = t' :=
  Subtype.ext (Prod.ext hc hw)

/-! ## 揃っている -/

/-- コンテキストの中で揃っている。コンテキストの語を範囲として、同じものを指す語は同じ語である（`Word.Aligned`）。
程度で、強制しない。外れても理由は要らない。文書の中で同義語を禁じること（`Diction.NoRephrasing`）は、文書の種類が決める。 -/
def Context.Aligned (c : Context) : Prop :=
  Word.Aligned c.words

/-- 揃ったコンテキストの語だけで書いた言葉遣いの並びは、言い直さない。 -/
theorem Context.Aligned.noRephrasing {c : Context} (h : c.Aligned) {ds : List Diction}
    (hw : ∀ w ∈ ds.flatMap Diction.words, w ∈ c.words) : Diction.NoRephrasing ds :=
  fun w hw₁ w' hw₂ hs => h w (hw w hw₁) w' (hw w' hw₂) hs

/-! ## 横の境界 -/

/-- 同じものを指す。`t.SameAs t'` は「コンテキストを付けた語 `t` と `t'` が同じものを指す」。
コンテキストの中では、語どうし（`Word.Synonym`）で見る。コンテキストをまたぐと、語だけでは何を指すか決まらないので、
コンテキストを付けた語どうしで見る。 -/
opaque Term.SameAs : Term → Term → Prop

/-- 横の境界。対等な二つのコンテキスト `c` と `c'` の語を、同じものを指すことで対応させたもの（翻訳）。
コンテキストをまたぐと言葉が違ってよい代わりに、この対応が要る（販売の「商品」と配送の「商品」）。 -/
structure Translation (c c' : Context) where
  pairs : List (Word × Word)  -- 対応させた語の組（c の語、c' の語）
  sameAs : ∀ p ∈ pairs, ∃ (h : p.1 ∈ c.words) (h' : p.2 ∈ c'.words),
    Term.SameAs ⟨(c, p.1), h⟩ ⟨(c', p.2), h'⟩  -- どの組も、同じものを指す

/-! ## 縦の境界

ソフトウェアは、見るコンテキストによって語る言葉が変わる。振る舞いはビジネスの言葉で、それを実現する仕組みはフレームワークの言葉で語る。
上のコンテキストと、それを実現する下のコンテキストの間を、ブロックの見出しと中身の言葉として結ぶ。
対応表（翻訳）としては書かない。それでは横の境界と区別できない。 -/

/-- 縦の境界。ブロック `b` の見出しの語（`hw b`）がどれも上のコンテキスト `upper` の語で、中身の語（`cw b`）がどれも
下のコンテキスト `lower` の語である。このとき、`b` で、下が上を実現する。見出しと中身から語を取り出す仕方は、
人が読むものの種類が決める（文書の節なら `Section.headingWords` と `Diction.words`、ソースなら `Source.Heading.words` と `Source.Body.words`）。 -/
def Context.Realizes {H C : Type} (upper lower : Context) (hw cw : Block H C → List Word) (b : Block H C) : Prop :=
  (∀ w ∈ hw b, w ∈ upper.words) ∧ ∀ w ∈ cw b, w ∈ lower.words

/-- 文書の節で、下が上を実現する。見出しを上の言葉で、本文を下の言葉で書く。 -/
def Context.RealizesIn (upper lower : Context) (s : Section) : Prop :=
  upper.Realizes lower Section.headingWords (fun s : Section => (Section.style s).diction.words) s

/-! ## ビジネスの言葉に寄せる

なるべくビジネスの言葉（上のコンテキスト）に寄せるのは、向きを持つ程度である。新しい量は作らず、
上のコンテキストの語彙を持つ読者の読む費用（`NoWorse`）で比べる。ビジネスに対応する語がないもの（リトライ・キャッシュなど）は、
下のコンテキストに残してよい。外れても理由は要らない。 -/

/-- 語彙を持つ。読者の読む前のモデルが、コンテキストのどの語も知っている。 -/
def Context.Fluent (c : Context) (R : Reader) : Prop :=
  ∀ w ∈ c.words, R.initial.Knows w

/-- コンテキストの語彙を持つ読者にとって、本文をそのコンテキストの語だけで書いた文書は、語彙の費用がかからない。 -/
theorem Context.vocabularyCost_eq_zero {c : Context} {R : Reader} (hk : c.Fluent R) {d : Document}
    (hw : ∀ s ∈ d.sections, ∀ w ∈ s.style.diction.words, w ∈ c.words) : R.vocabularyCost d = 0 := by
  apply R.vocabularyCost_eq_zero
  apply List.filter_eq_nil_iff.mpr
  intro w hm
  obtain ⟨s, hs, hws⟩ := List.mem_flatMap.mp hm
  simp [hk w (hw s hs w hws)]

/-- ビジネスの言葉に寄せる。上のコンテキストの語彙を持つ読者にとって、本文を上のコンテキストの語だけで書いた文書は、
ブロックの木の費用と種類の費用が同じどの文書より、読む費用が大きくない（程度）。 -/
theorem Context.noWorse_of_words {upper : Context} {R : Reader} (hk : upper.Fluent R) {d d' : Document}
    (hw : ∀ s ∈ d.sections, ∀ w ∈ s.style.diction.words, w ∈ upper.words)
    (ht : R.treeCost d = R.treeCost d') (hg : R.genreCost d = R.genreCost d') : NoWorse R.totalCost d d' := by
  show R.treeCost d + R.genreCost d + R.vocabularyCost d ≤ R.treeCost d' + R.genreCost d' + R.vocabularyCost d'
  rw [Context.vocabularyCost_eq_zero hk hw, ht, hg]
  exact Nat.le_add_right _ _

end Knowledge.DomainModeling
