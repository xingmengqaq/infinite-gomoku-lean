import Gomoku.Leaves.S032
import Gomoku.Leaves.S033
import Gomoku.Leaves.S034
import Gomoku.Leaves.S035
import Gomoku.Leaves.S036
import Gomoku.Leaves.S037
import Gomoku.Leaves.S038
import Gomoku.Leaves.S039

namespace Gomoku.Leaves.Group04

def cases := ((((segment 32) ++ (segment 33)) ++ ((segment 34) ++ (segment 35))) ++ (((segment 36) ++ (segment 37)) ++ ((segment 38) ++ (segment 39))))
theorem won : AllWon cases := (appendWon (appendWon (appendWon S032.won S033.won) (appendWon S034.won S035.won)) (appendWon (appendWon S036.won S037.won) (appendWon S038.won S039.won)))

end Gomoku.Leaves.Group04
