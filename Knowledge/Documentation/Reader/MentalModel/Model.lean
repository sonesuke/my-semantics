import Knowledge.Documentation.Document.Style.Diction

/-! # 頭の中のモデル

読み手が節を読み取って、頭の中に作るモデル。読み進めるにつれて変わる。 -/

namespace Knowledge.Documentation

/-- 語彙。語と概念の対応。 -/
opaque Vocabulary : Type

/-- `v.Knows w` は「語彙 `v` が、語 `w` を知っている」。語に対応する概念を持つ。 -/
opaque Vocabulary.Knows : Vocabulary → Word → Prop

/-- 保持する命題や事例 -/
opaque Beliefs : Type

/-- 説明・判断・実行の能力 -/
opaque Abilities : Type

/-- 頭の中のモデル。読み手が節を読み取って作るもの。読み進めるにつれて変わる。誤解を含む状態も扱う。 -/
structure MentalModel where
  vocabulary : Vocabulary  -- 語と概念の対応
  beliefs : Beliefs        -- 覚えている命題や事例
  abilities : Abilities    -- 説明・判断・実行の能力

/-- `K.Knows w` は「頭の中のモデル `K` が、語 `w` を知っている」。 -/
def MentalModel.Knows (K : MentalModel) (w : Word) : Prop :=
  K.vocabulary.Knows w

end Knowledge.Documentation
