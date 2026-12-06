import Knowledge.InformationArchitecture.Block.Model
import Knowledge.InformationArchitecture.Map.Model

/-! # 情報アーキテクチャ

情報をどう並べ、どう名前を付けるか。情報の中身（伝えたい事柄、置き場所が持つ事実）は持たない。
人が読むもの（ドキュメントもソースも）は、二つの名前の木をなす。ファイルの中はブロックの木（`Block`）、
ファイルの並びは地図（`Map`）で、両者はファイルでつながる。どちらも、名前（見出し・ディレクトリとファイルの名前）が
一段下を要約していれば中身を読まずに済み、その効き目を費用（読む費用・探す費用）で測る。
文書（Documentation）もソース（Development）も使う土台なので、どちらにも置かず、ここに置く。 -/
