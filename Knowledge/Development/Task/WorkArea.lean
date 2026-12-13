import Knowledge.Development.Artifact.Model

/-! # 作業領域

作業領域は、Task が触れてよい所で、地図の区域（`Map.Zone`）で表す。ここには、区域を成果物の断面に当てたときの見え方を置く。 -/

namespace Knowledge.Development

open Knowledge.InformationArchitecture (Map)

/-! ## 区域

区域（`Map.Zone`）は、断面の地図の節（ディレクトリかファイル）の並びで、触れてよい場所を渡すのに使う。
節は根からの名前の道で指すので、どの時点の断面にも当てられる。 -/

/-- 区域の置き場所。区域の節が指すファイル（`Map.Zone.files`）を、地図の順に並べたもの。 -/
noncomputable def Artifact.zonePlaces (a : Artifact) (z : Map.Zone) : List Place :=
  z.files a.map

/-- 区域の外で一致する。二つの断面の、区域の外の置き場所が同じ（同じ道に同じ置き場所が、同じ順に並ぶ）。 -/
def Artifact.SameOutside (z : Map.Zone) (a b : Artifact) : Prop :=
  z.SameOutside a.map b.map

/-- 区域のソース。区域の置き場所のうち、ソースであるもの。 -/
noncomputable def Artifact.zoneSources (a : Artifact) (z : Map.Zone) : List Source :=
  (a.zonePlaces z).filterMap Place.source?

/-- 区域の外のソース。区域の外の置き場所のうち、ソースであるもの。 -/
noncomputable def Artifact.outsideSources (a : Artifact) (z : Map.Zone) : List Source :=
  (z.outsideFiles a.map).filterMap Place.source?

/-- 区域の外で一致する二つの断面は、区域の外のソースが同じ。 -/
theorem Artifact.SameOutside.outsideSources_eq {z : Map.Zone} {a b : Artifact} (h : Artifact.SameOutside z a b) :
    a.outsideSources z = b.outsideSources z := by
  simp only [Artifact.outsideSources, Map.Zone.outsideFiles]
  rw [show z.outside a.map = z.outside b.map from h]

/-- 断面全体を区域にすれば、区域の置き場所は、断面の置き場所すべてである。 -/
theorem Artifact.zonePlaces_whole (a : Artifact) : a.zonePlaces Map.Zone.whole = a.places :=
  Map.Zone.files_whole a.map

/-- 断面全体を区域にすれば、どの二つの断面も、区域の外で一致する。 -/
theorem Artifact.sameOutside_whole (a b : Artifact) : Artifact.SameOutside Map.Zone.whole a b :=
  Map.Zone.sameOutside_whole a.map b.map

end Knowledge.Development
