import Gomoku.Leaves.S040
import Gomoku.Leaves.S041
import Gomoku.Leaves.S042
import Gomoku.Leaves.S043
import Gomoku.Leaves.S044
import Gomoku.Leaves.S045
import Gomoku.Leaves.S046
import Gomoku.Leaves.S047

namespace Gomoku.Leaves.Group05

def cases := ((((segment 40) ++ (segment 41)) ++ ((segment 42) ++ (segment 43))) ++ (((segment 44) ++ (segment 45)) ++ ((segment 46) ++ (segment 47))))
theorem won : AllWon cases := (appendWon (appendWon (appendWon S040.won S041.won) (appendWon S042.won S043.won)) (appendWon (appendWon S044.won S045.won) (appendWon S046.won S047.won)))

end Gomoku.Leaves.Group05
