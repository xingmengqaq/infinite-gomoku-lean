import Gomoku.Completion
import Gomoku.Leaves
import Gomoku.Archive

namespace Gomoku

/-- Black wins after placing the first stone at the origin and receiving any
    legal first White move outside the 24 exceptional central cells. -/
theorem outside24 {p : Cell} (legal : p ≠ (0,0)) (outside : p ∉ archived24) : FirstWin p :=
  exteriorOfCatalogue Leaves.verified legal (fun h => outside ((archived24_matches p).mpr h))

/-- On the empty integer plane, under freestyle rules, Black can force five in a row. -/
theorem blackWins : EmptyBlackWin := by
  apply emptyFromFirst
  intro p hp
  by_cases central : p ∈ archived24
  · exact central24_win ((archived24_matches p).mp central)
  · exact outside24 hp central

end Gomoku

