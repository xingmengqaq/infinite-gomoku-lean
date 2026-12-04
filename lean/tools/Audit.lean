import Gomoku
import Lean.Elab.Command
import Lean.Util.CollectAxioms

#check Gomoku.central24_count
#check Gomoku.archived24_matches
#check Gomoku.central24_win
#check Gomoku.outside24
#check Gomoku.blackWins

example : Gomoku.BlackWins .black (Gomoku.stones []) (Gomoku.stones []) :=
  Gomoku.blackWins

open Lean in
run_cmd do
  let mut nativeChecks : Nat := 0
  for n in ← collectAxioms ``Gomoku.blackWins do
    if [``propext, ``Quot.sound, ``Classical.choice].contains n then continue
    let type := (← getConstInfo n).type
    let_expr Eq α _ rhs := type | throwError "Unexpected axiom {n} of type {type}"
    unless n.toString.contains "._native.decide.ax_" && α.isConstOf ``Bool && rhs.isConstOf ``Bool.true do
      throwError "Unexpected axiom {n} of type {type}"
    nativeChecks := nativeChecks + 1
  logInfo m!"Verified {nativeChecks} native Boolean checks in the axiom dependencies of Gomoku.blackWins."

#print axioms Gomoku.blackWins
