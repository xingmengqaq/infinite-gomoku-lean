import Gomoku.Leaves.S024
import Gomoku.Leaves.S025
import Gomoku.Leaves.S026
import Gomoku.Leaves.S027
import Gomoku.Leaves.S028
import Gomoku.Leaves.S029
import Gomoku.Leaves.S030
import Gomoku.Leaves.S031

namespace Gomoku.Leaves.Group03

def cases := ((((segment 24) ++ (segment 25)) ++ ((segment 26) ++ (segment 27))) ++ (((segment 28) ++ (segment 29)) ++ ((segment 30) ++ (segment 31))))
theorem won : AllWon cases := (appendWon (appendWon (appendWon S024.won S025.won) (appendWon S026.won S027.won)) (appendWon (appendWon S028.won S029.won) (appendWon S030.won S031.won)))

end Gomoku.Leaves.Group03
