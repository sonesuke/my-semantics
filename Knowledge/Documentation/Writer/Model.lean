import Knowledge.Documentation.Document.Model

/-! # 書き手のモデル

書き手は、伝えたいことを、種類に従って、節の並びにする。伝えたいことと従う種類は書き手の胸の内にある。 -/

namespace Knowledge.Documentation

/-- 書き手。伝えたいことと、従う種類を持つ。 -/
structure Writer where
  content : Content  -- 伝えたいこと
  genre : Genre      -- 従う種類

end Knowledge.Documentation
