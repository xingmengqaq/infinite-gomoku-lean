import Gomoku.Leaves.S096
import Gomoku.Leaves.S097
import Gomoku.Leaves.S098
import Gomoku.Leaves.S099
import Gomoku.Leaves.S100
import Gomoku.Leaves.S101
import Gomoku.Leaves.S102
import Gomoku.Leaves.S103

namespace Gomoku.Leaves.Group12

def cases := ((((segment 96) ++ (segment 97)) ++ ((segment 98) ++ (segment 99))) ++ (((segment 100) ++ (segment 101)) ++ ((segment 102) ++ (segment 103))))
theorem won : AllWon cases := (appendWon (appendWon (appendWon S096.won S097.won) (appendWon S098.won S099.won)) (appendWon (appendWon S100.won S101.won) (appendWon S102.won S103.won)))

end Gomoku.Leaves.Group12
