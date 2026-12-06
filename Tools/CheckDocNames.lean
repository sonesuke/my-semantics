import Lean

/-! # md に書いた Lean の名前の検査

説明の md の節「Lean で読むもの」は、Lean の宣言の名前を並べる。これは名前の写しなので、Lean で名前を変えたり消したりすると、
md だけが古いまま残り得る。この検査は、`Knowledge/` の下のすべてのモジュールを読み込み、md に書いた名前がどれも
宣言として実在するかを確かめる。CI で走らせれば、名前の一覧は、一致が検査された写し（`Artifact.SyncedCopy`）になる。 -/

open Lean System

/-- `Knowledge/` の下の `.lean` ファイルを、モジュール名にする。 -/
def knowledgeModules : IO (Array Name) := do
  let files ← FilePath.walkDir "Knowledge"
  return files.filterMap fun f =>
    if f.extension == some "lean" then
      let parts := (f.withExtension "").components
      some (parts.foldl (fun n s => Name.str n s) Name.anonymous)
    else none

/-- `Knowledge/` の下の説明の md（`index.md` を除く）。 -/
def docFiles : IO (Array FilePath) := do
  let files ← FilePath.walkDir "Knowledge"
  return files.filter fun f => f.extension == some "md" && f.fileName != some "index.md"

/-- md の節「Lean で読むもの」の中で、インラインコードに書いた名前。ファイル名（`.lean`・`.md`）は除く。 -/
def namesInDoc (text : String) : List String := Id.run do
  let mut inSection := false
  let mut out : List String := []
  for line in text.splitOn "\n" do
    if line.startsWith "## " then
      inSection := line == "## Lean で読むもの"
    else if inSection then
      let pieces := line.splitOn "`"
      for i in [0:pieces.length] do
        if i % 2 == 1 then
          let n := pieces[i]!
          unless n.endsWith ".lean" || n.endsWith ".md" || n.endsWith "/" || n.isEmpty do
            out := n :: out
  return out.reverse

/-- 名前の前に付き得る名前空間。md では、トピックの名前空間を省いて書く。 -/
def prefixes : List String :=
  ["", "Knowledge.Development.", "Knowledge.Development.GitHub.", "Knowledge.Documentation.",
    "Knowledge.InformationArchitecture.", "Knowledge.Discipline.", "Knowledge.DomainModeling."]

/-- 名前 `n` が、宣言の名前の集まり `names` にあるか。`X.*` は、`X.` で始まる宣言があるか。
名前空間を書かない短い名前（例：`fulfilled`）は、それで終わる宣言があるかで見る。 -/
def resolves (names : Array String) (n : String) : Bool :=
  if n.endsWith ".*" then
    let base := String.ofList (n.toList.dropLast)
    prefixes.any fun p => names.any (·.startsWith (p ++ base))
  else
    prefixes.any (fun p => names.contains (p ++ n)) || names.any (·.endsWith ("." ++ n))

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mods ← knowledgeModules
  let env ← importModules (mods.map fun m => { module := m }) {}
  let names := env.constants.fold (init := #[]) fun acc c _ => acc.push c.toString
  let mut bad := 0
  for f in ← docFiles do
    let text ← IO.FS.readFile f
    for n in namesInDoc text do
      unless resolves names n do
        IO.eprintln s!"{f}: `{n}` は Lean の宣言にない"
        bad := bad + 1
  if bad == 0 then
    IO.println "md に書いた Lean の名前は、どれも実在する。"
    return 0
  else
    return 1
