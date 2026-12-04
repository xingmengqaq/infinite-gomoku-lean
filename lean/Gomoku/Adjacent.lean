import Gomoku.AdjacentCover
import Gomoku.G2
import Gomoku.G5

namespace Gomoku

theorem adjacentWins : BlackWins .black (stones [(0,0)]) (stones [(0,1)]) := by
  apply BlackWins.play (1,1) (by unfold stones; decide) (by unfold stones; decide)
  rw [← stones_cons]
  apply reorder (b := [(0,0),(1,1)]) (w := [(0,1)]) _ (by decide) (by decide)
  apply BlackWins.reply
  · intro q _ _
    rw [← stones_cons]
    exact shortBoard (by simp)
  · intro q hb hw
    by_cases he : q ∈ ([(-1,-1),(1,0),(2,2)] : List Cell)
    · rw [← stones_cons]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact reorder ((Frame.mk false true true (0,1)).board g2Wins) (by decide) (by decide)
      · exact reorder ((Frame.mk false false false (0,1)).board g5Wins) (by decide) (by decide)
      · exact reorder ((Frame.mk true false false (0,1)).board g2Wins) (by decide) (by decide)
    · exact (adjacentCover q he hb hw).2

end Gomoku
