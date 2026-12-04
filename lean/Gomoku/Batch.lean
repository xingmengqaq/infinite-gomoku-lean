import Gomoku.Fast

namespace Gomoku.Leaves
open Lean

opaque catalogue : List Base := ((Json.parse (include_str "../data/leaves/bases.json")).bind
  (fromJson? (α := List Base))).toOption.getD []

def segment (n : Nat) := (catalogue.drop (12*n)).take 12

def decodeRows (txt : String) : List BaseRow :=
  ((Json.parse txt).bind (fun j => j.getObjValAs? (List BaseRow) "rows")).toOption.getD []

def AllWon (bs : List Base) := ∀ s ∈ bs, Base.Won s

theorem appendWon {a b : List Base} (ha : AllWon a) (hb : AllWon b) : AllWon (a ++ b) := by
  intro s hs
  exact (List.mem_append.mp hs).elim (ha s) (hb s)

end Gomoku.Leaves

