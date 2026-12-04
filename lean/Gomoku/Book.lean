import Gomoku.Replay
import Lean.Data.Json

namespace Gomoku

open Lean

private def parseNode (row : Json) : Except String Node := do
  match ← (← row.getArrVal? 0).getStr? with
  | "end" => return .attack (← fromJson? (← row.getArrVal? 1)) none
  | "move" =>
    return .attack (← fromJson? (← row.getArrVal? 1)) (some (← (← row.getArrVal? 2).getNat?))
  | "reply" =>
    return .defend (← (← row.getArrVal? 1).getNat?) (← fromJson? (← row.getArrVal? 2))
  | tag => throw s!"unknown strategy instruction {tag}"

structure Book where
  nodes : Array Node
  root : Nat
  deriving Inhabited

def readBook (text : String) : Except String Book := do
  let doc ← Json.parse text
  let nodes ← (← (← doc.getObjVal? "nodes").getArr?).mapM parseNode
  return ⟨nodes, ← (← doc.getObjVal? "root").getNat?⟩

def Book.check (book : Book) (fuel : Nat) (side : Turn) (b w : List Cell)
    (excluded : List Cell := []) : Bool :=
  replay book.nodes fuel book.root side b w [] excluded

theorem Book.sound {book : Book} {fuel t b w}
    (ok : book.check fuel t b w = true) (disjoint : ∀ p ∈ b, p ∉ w) :
    BlackWins t (stones b) (stones w) := certificate ok disjoint

end Gomoku
