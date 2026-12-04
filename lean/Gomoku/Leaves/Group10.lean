import Gomoku.Leaves.S080
import Gomoku.Leaves.S081
import Gomoku.Leaves.S082
import Gomoku.Leaves.S083
import Gomoku.Leaves.S084
import Gomoku.Leaves.S085
import Gomoku.Leaves.S086
import Gomoku.Leaves.S087

namespace Gomoku.Leaves.Group10

def cases := ((((segment 80) ++ (segment 81)) ++ ((segment 82) ++ (segment 83))) ++ (((segment 84) ++ (segment 85)) ++ ((segment 86) ++ (segment 87))))
theorem won : AllWon cases := (appendWon (appendWon (appendWon S080.won S081.won) (appendWon S082.won S083.won)) (appendWon (appendWon S084.won S085.won) (appendWon S086.won S087.won)))

end Gomoku.Leaves.Group10
