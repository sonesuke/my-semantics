import Knowledge.Development.Artifact.Model

/-! # 仕様のドキュメントの読者

仕様のドキュメントの読者の役割と、読者が答えを知りたい問い。文書の知識（Documentation）の役割を、断面の仕様に当てはめる。
読者は、過去の Issue と PR を読まずに、今の仕様を知りたい人である。実装する人（開発者）も、Issue を書く人（Requestor）も、この役割で読む。
仕様の項目は、どれも読者の問いのどれかに答える（`Artifact.Spec.Item.question`）。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-! ## 読者の問い -/

/-- 誰が成果物を使うのか（アクター） -/
def Artifact.Spec.Reader.Question.who : Topic := ⟨"誰が成果物を使うのか"⟩

/-- 何をするのか（要求の目的） -/
def Artifact.Spec.Reader.Question.act : Topic := ⟨"何をするのか"⟩

/-- どの状態から、どの振る舞いを順に動かすと、どの状態に着くのか（ユースケースの始まりの状態・振る舞いの列・期待値） -/
def Artifact.Spec.Reader.Question.flow : Topic := ⟨"どの状態から、どの振る舞いを順に動かすと、どの状態に着くのか"⟩

/-- 状態は何でできていて、それぞれどの値をとるのか（期待される振る舞いの因子と水準） -/
def Artifact.Spec.Reader.Question.factors : Topic := ⟨"状態は何でできていて、それぞれどの値をとるのか"⟩

/-- どの操作を、どの状態で、どの引数を渡して動かすと、どの状態になると期待されるのか（期待される振る舞いの、状態と引数の組と期待値） -/
def Artifact.Spec.Reader.Question.expected : Topic := ⟨"どの操作を、どの状態で、どの引数を渡して動かすと、どの状態になると期待されるのか"⟩

/-- どうなれば実現したと言えるのか（要件） -/
def Artifact.Spec.Reader.Question.done : Topic := ⟨"どうなれば実現したと言えるのか"⟩

/-- 何が選べないのか（制約） -/
def Artifact.Spec.Reader.Question.constraint : Topic := ⟨"何が選べないのか"⟩

/-- ソースは何に従うのか（設計ルール） -/
def Artifact.Spec.Reader.Question.rule : Topic := ⟨"ソースは何に従うのか"⟩

/-- その設計ルールは、どの要件や制約から決まったのか（設計ルールの出どころ `Artifact.ruleBasis`） -/
def Artifact.Spec.Reader.Question.ruleBasis : Topic := ⟨"その設計ルールは、どの要件や制約から決まったのか"⟩

/-- 項目が答える問い。要件は、それを導いた要求が実現したと言えるかの条件に答える。
機能要件と非機能要件は分けない。どちらも、要求が実現したと言えるかに答えるので、同じ問いになる。
横断的で選べない条件は制約が、ソースの書き方の決まりは設計ルールが受け持つ。 -/
def Artifact.Spec.Item.question : Artifact.Spec.Item → Topic
  | .actor _ => Artifact.Spec.Reader.Question.who
  | .need _ => Artifact.Spec.Reader.Question.act
  | .useCase _ => Artifact.Spec.Reader.Question.flow
  | .behavior _ => Artifact.Spec.Reader.Question.expected
  | .requirement _ => Artifact.Spec.Reader.Question.done
  | .constraint _ => Artifact.Spec.Reader.Question.constraint
  | .rule _ => Artifact.Spec.Reader.Question.rule

/-! ## 読者の役割 -/

/-- 仕様を読む人の目的。今の仕様を知るために、どの項目の問いにも答えが要る。期待される振る舞いについては因子と水準に、
設計ルールについてはその出どころにも答えが要る。 -/
def Artifact.Spec.Reader.purpose : Purpose where
  needs t := (∃ x : Artifact.Spec.Item, t = x.question) ∨ t = Artifact.Spec.Reader.Question.factors ∨
    t = Artifact.Spec.Reader.Question.ruleBasis

/-- 仕様のドキュメントの読者の役割 -/
def Artifact.Spec.reader : Role :=
  ⟨[Artifact.Spec.Reader.purpose], by simp⟩

end Knowledge.Development
