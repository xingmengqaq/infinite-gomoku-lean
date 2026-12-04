import Gomoku.Book

namespace Gomoku

private opaque book : Book :=
  (readBook (include_str "../../plane_v3/runs/worker_upstream/r4/proof_g2/objects/372781b1370775f2ce5317c6f9a64c845e4a195fccf43bdef7cae76ccb30f803.json")).toOption.getD default

set_option maxHeartbeats 0 in
theorem orbit20Wins : BlackWins .black (stones [(0,0)]) (stones [(2,0)]) := by
  apply Book.sound (book := book) (fuel := 63)
  · decide +native
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    decide

end Gomoku
