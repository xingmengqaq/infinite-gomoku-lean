import Gomoku.Book

namespace Gomoku

private opaque g2Book : Book :=
  (readBook (include_str "../../plane_v3/runs/main_agent/pairs/g2-complete-four.json")).toOption.getD default

set_option maxHeartbeats 0 in
/-- G2 in the coordinates of its published strategy. -/
theorem g2Wins : BlackWins .black (stones [(-1,0),(0,1)]) (stones [(0,0),(1,2)]) := by
  apply Book.sound (book := g2Book) (fuel := 75)
  · decide +native
  · intro p hp
    simp [List.mem_cons] at hp
    rcases hp with rfl | rfl <;> decide

end Gomoku
