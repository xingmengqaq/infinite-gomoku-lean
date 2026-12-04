import Gomoku.Leaves.S072
import Gomoku.Leaves.S073
import Gomoku.Leaves.S074
import Gomoku.Leaves.S075
import Gomoku.Leaves.S076
import Gomoku.Leaves.S077
import Gomoku.Leaves.S078
import Gomoku.Leaves.S079

namespace Gomoku.Leaves.Group09

def cases := ((((segment 72) ++ (segment 73)) ++ ((segment 74) ++ (segment 75))) ++ (((segment 76) ++ (segment 77)) ++ ((segment 78) ++ (segment 79))))
theorem won : AllWon cases := (appendWon (appendWon (appendWon S072.won S073.won) (appendWon S074.won S075.won)) (appendWon (appendWon S076.won S077.won) (appendWon S078.won S079.won)))

end Gomoku.Leaves.Group09
