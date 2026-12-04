import Gomoku.Leaves.S008
import Gomoku.Leaves.S009
import Gomoku.Leaves.S010
import Gomoku.Leaves.S011
import Gomoku.Leaves.S012
import Gomoku.Leaves.S013
import Gomoku.Leaves.S014
import Gomoku.Leaves.S015

namespace Gomoku.Leaves.Group01

def cases := ((((segment 8) ++ (segment 9)) ++ ((segment 10) ++ (segment 11))) ++ (((segment 12) ++ (segment 13)) ++ ((segment 14) ++ (segment 15))))
theorem won : AllWon cases := (appendWon (appendWon (appendWon S008.won S009.won) (appendWon S010.won S011.won)) (appendWon (appendWon S012.won S013.won) (appendWon S014.won S015.won)))

end Gomoku.Leaves.Group01
