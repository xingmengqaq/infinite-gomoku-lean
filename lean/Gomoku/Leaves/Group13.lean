import Gomoku.Leaves.S104
import Gomoku.Leaves.S105
import Gomoku.Leaves.S106
import Gomoku.Leaves.S107
import Gomoku.Leaves.S108
import Gomoku.Leaves.S109
import Gomoku.Leaves.S110
import Gomoku.Leaves.S111

namespace Gomoku.Leaves.Group13

def cases := ((((segment 104) ++ (segment 105)) ++ ((segment 106) ++ (segment 107))) ++ (((segment 108) ++ (segment 109)) ++ ((segment 110) ++ (segment 111))))
theorem won : AllWon cases := (appendWon (appendWon (appendWon S104.won S105.won) (appendWon S106.won S107.won)) (appendWon (appendWon S108.won S109.won) (appendWon S110.won S111.won)))

end Gomoku.Leaves.Group13
