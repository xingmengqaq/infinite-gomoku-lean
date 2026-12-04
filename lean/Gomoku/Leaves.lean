import Gomoku.Leaves.Group00
import Gomoku.Leaves.Group01
import Gomoku.Leaves.Group02
import Gomoku.Leaves.Group03
import Gomoku.Leaves.Group04
import Gomoku.Leaves.Group05
import Gomoku.Leaves.Group06
import Gomoku.Leaves.Group07
import Gomoku.Leaves.Group08
import Gomoku.Leaves.Group09
import Gomoku.Leaves.Group10
import Gomoku.Leaves.Group11
import Gomoku.Leaves.Group12
import Gomoku.Leaves.Group13

namespace Gomoku.Leaves

private def combined := (((Group00.cases ++ (Group01.cases ++ Group02.cases)) ++ ((Group03.cases ++ Group04.cases) ++ (Group05.cases ++ Group06.cases))) ++ ((Group07.cases ++ (Group08.cases ++ Group09.cases)) ++ ((Group10.cases ++ Group11.cases) ++ (Group12.cases ++ Group13.cases))))
private theorem joined : AllWon combined := (appendWon (appendWon (appendWon Group00.won (appendWon Group01.won Group02.won)) (appendWon (appendWon Group03.won Group04.won) (appendWon Group05.won Group06.won))) (appendWon (appendWon Group07.won (appendWon Group08.won Group09.won)) (appendWon (appendWon Group10.won Group11.won) (appendWon Group12.won Group13.won))))
private theorem same : combined = catalogue := by decide +native
theorem verified : AllWon catalogue := same ▸ joined

end Gomoku.Leaves
