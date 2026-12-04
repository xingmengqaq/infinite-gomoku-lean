import Gomoku.Book

namespace Gomoku

private opaque g5Book : Book :=
  (readBook (include_str "../../plane_v3/runs/worker_orbits/proof_g5/certificates/m26.json")).toOption.getD default

set_option maxHeartbeats 0 in
/-- G5 in the coordinates of its published strategy. -/
theorem g5Wins : BlackWins .black (stones [(0,-1),(1,0)]) (stones [(0,0),(1,-1)]) := by
  apply Book.sound (book := g5Book) (fuel := 53)
  · decide +native
  · intro p hp
    simp [List.mem_cons] at hp
    rcases hp with rfl | rfl <;> decide

end Gomoku
