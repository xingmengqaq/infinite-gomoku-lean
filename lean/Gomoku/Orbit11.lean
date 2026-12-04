import Gomoku.Book

namespace Gomoku

private opaque book : Book :=
  (readBook (include_str "../../plane_v3/runs/worker_upstream/r4/proof_g2/objects/c863b582150ffdc9fb5a89b3c6cb42503cf4145bd769680e3285dc60ffc5c217.json")).toOption.getD default

set_option maxHeartbeats 0 in
theorem orbit11Wins : BlackWins .black (stones [(0,0)]) (stones [(1,1)]) := by
  apply Book.sound (book := book) (fuel := 63)
  · decide +native
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    decide

end Gomoku
