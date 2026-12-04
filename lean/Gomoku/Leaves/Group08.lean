import Gomoku.Leaves.S064
import Gomoku.Leaves.S065
import Gomoku.Leaves.S066
import Gomoku.Leaves.S067
import Gomoku.Leaves.S068
import Gomoku.Leaves.S069
import Gomoku.Leaves.S070
import Gomoku.Leaves.S071

namespace Gomoku.Leaves.Group08

def cases := ((((segment 64) ++ (segment 65)) ++ ((segment 66) ++ (segment 67))) ++ (((segment 68) ++ (segment 69)) ++ ((segment 70) ++ (segment 71))))
theorem won : AllWon cases := (appendWon (appendWon (appendWon S064.won S065.won) (appendWon S066.won S067.won)) (appendWon (appendWon S068.won S069.won) (appendWon S070.won S071.won)))

end Gomoku.Leaves.Group08
