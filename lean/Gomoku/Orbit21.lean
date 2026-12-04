import Gomoku.Book

namespace Gomoku

private opaque book : Book :=
  (readBook (include_str "../../plane_v3/runs/worker_orbits/orbit/orbit-2-1.json")).toOption.getD default

set_option maxHeartbeats 0 in
theorem orbit21Wins : BlackWins .black (stones [(0,0)]) (stones [(-2,1)]) := by
  apply Book.sound (book := book) (fuel := 77)
  · decide +native
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    decide

end Gomoku
