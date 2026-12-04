import Gomoku.Leaves.S000
import Gomoku.Leaves.S001
import Gomoku.Leaves.S002
import Gomoku.Leaves.S003
import Gomoku.Leaves.S004
import Gomoku.Leaves.S005
import Gomoku.Leaves.S006
import Gomoku.Leaves.S007

namespace Gomoku.Leaves.Group00

def cases := ((((segment 0) ++ (segment 1)) ++ ((segment 2) ++ (segment 3))) ++ (((segment 4) ++ (segment 5)) ++ ((segment 6) ++ (segment 7))))
theorem won : AllWon cases := (appendWon (appendWon (appendWon S000.won S001.won) (appendWon S002.won S003.won)) (appendWon (appendWon S004.won S005.won) (appendWon S006.won S007.won)))

end Gomoku.Leaves.Group00
