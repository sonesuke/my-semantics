import Knowledge.Documentation.Document.Style.Diction

/-! # 頭の中のモデル

読み手が節を読み取って、頭の中に作るモデル。 -/

namespace Knowledge.Documentation

/-- 頭の中のモデル。読み手が節を読み取って作るもの。誤解を含む状態も扱う。 -/
opaque MentalModel : Type

/-- `K.Knows w` は「頭の中のモデル `K` が、語 `w` を知っている」。語に対応する概念を持つ。 -/
opaque MentalModel.Knows : MentalModel → Word → Prop

end Knowledge.Documentation
