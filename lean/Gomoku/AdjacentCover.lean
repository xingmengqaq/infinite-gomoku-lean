import Gomoku.OpeningRules

namespace Gomoku

private opaque adjacentBook : Book :=
  (readBook (include_str "../../plane_v3/runs/worker_upstream/r3/sources/5dbefa6d61d44133c518db6c0d75088e8d0fd1342b2482a63eaed65e1457da4a.json")).toOption.getD default

set_option maxHeartbeats 0 in
theorem adjacentCover : Solved .white [(-1,-1),(1,0),(2,2)]
    (stones [(0,0),(1,1)]) (stones [(0,1)]) := by
  apply Book.cover (book := adjacentBook) (fuel := 75)
  · decide +native
  · intro p hp
    simp [List.mem_cons] at hp
    rcases hp with rfl | rfl <;> decide

end Gomoku
