import Gomoku.Leaves.S056
import Gomoku.Leaves.S057
import Gomoku.Leaves.S058
import Gomoku.Leaves.S059
import Gomoku.Leaves.S060
import Gomoku.Leaves.S061
import Gomoku.Leaves.S062
import Gomoku.Leaves.S063

namespace Gomoku.Leaves.Group07

def cases := ((((segment 56) ++ (segment 57)) ++ ((segment 58) ++ (segment 59))) ++ (((segment 60) ++ (segment 61)) ++ ((segment 62) ++ (segment 63))))
theorem won : AllWon cases := (appendWon (appendWon (appendWon S056.won S057.won) (appendWon S058.won S059.won)) (appendWon (appendWon S060.won S061.won) (appendWon S062.won S063.won)))

end Gomoku.Leaves.Group07
