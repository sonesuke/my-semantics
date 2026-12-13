import Knowledge.Development.Behavior.Model

/-! # 外から見える振る舞い

外から見える振る舞いは、変えて本番に出ると、利用者の操作やデータが残るので、戻せない。取り返しのつかなさの源である。 -/

namespace Knowledge.Development

/-- 外から見える。振る舞いが、成果物の外の利用者から観測できる（ログイン画面の「送る」）。どの振る舞いが外から見えるかは、人が判定する。 -/
opaque Behavior.Exposed : Behavior → Prop

end Knowledge.Development
