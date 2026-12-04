import Gomoku.Leaves.S048
import Gomoku.Leaves.S049
import Gomoku.Leaves.S050
import Gomoku.Leaves.S051
import Gomoku.Leaves.S052
import Gomoku.Leaves.S053
import Gomoku.Leaves.S054
import Gomoku.Leaves.S055

namespace Gomoku.Leaves.Group06

def cases := ((((segment 48) ++ (segment 49)) ++ ((segment 50) ++ (segment 51))) ++ (((segment 52) ++ (segment 53)) ++ ((segment 54) ++ (segment 55))))
theorem won : AllWon cases := (appendWon (appendWon (appendWon S048.won S049.won) (appendWon S050.won S051.won)) (appendWon (appendWon S052.won S053.won) (appendWon S054.won S055.won)))

end Gomoku.Leaves.Group06
