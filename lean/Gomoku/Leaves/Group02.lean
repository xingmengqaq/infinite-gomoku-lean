import Gomoku.Leaves.S016
import Gomoku.Leaves.S017
import Gomoku.Leaves.S018
import Gomoku.Leaves.S019
import Gomoku.Leaves.S020
import Gomoku.Leaves.S021
import Gomoku.Leaves.S022
import Gomoku.Leaves.S023

namespace Gomoku.Leaves.Group02

def cases := ((((segment 16) ++ (segment 17)) ++ ((segment 18) ++ (segment 19))) ++ (((segment 20) ++ (segment 21)) ++ ((segment 22) ++ (segment 23))))
theorem won : AllWon cases := (appendWon (appendWon (appendWon S016.won S017.won) (appendWon S018.won S019.won)) (appendWon (appendWon S020.won S021.won) (appendWon S022.won S023.won)))

end Gomoku.Leaves.Group02
