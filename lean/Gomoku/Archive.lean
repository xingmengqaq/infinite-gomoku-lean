import Gomoku.First

namespace Gomoku
open Lean

/-- The exception list in the original black-move-28 opening classification. -/
opaque archived24 : List Cell :=
  let text := include_str "../../results/five_search_20261122/round_0005/first-move-bound-except-24.json"
  ((Json.parse text).bind (fun j => j.getObjValAs? (List Cell) "unresolved_white_first_squares")).toOption.getD []

theorem archived24_matches (p : Cell) : p ∈ archived24 ↔ p ∈ central24 := by
  have same : stones archived24 = stones central24 := sameStones (by decide +native)
  exact Iff.of_eq (congrFun same p)

end Gomoku

