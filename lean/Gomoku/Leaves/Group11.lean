import Gomoku.Leaves.S088
import Gomoku.Leaves.S089
import Gomoku.Leaves.S090
import Gomoku.Leaves.S091
import Gomoku.Leaves.S092
import Gomoku.Leaves.S093
import Gomoku.Leaves.S094
import Gomoku.Leaves.S095

namespace Gomoku.Leaves.Group11

def cases := ((((segment 88) ++ (segment 89)) ++ ((segment 90) ++ (segment 91))) ++ (((segment 92) ++ (segment 93)) ++ ((segment 94) ++ (segment 95))))
theorem won : AllWon cases := (appendWon (appendWon (appendWon S088.won S089.won) (appendWon S090.won S091.won)) (appendWon (appendWon S092.won S093.won) (appendWon S094.won S095.won)))

end Gomoku.Leaves.Group11
