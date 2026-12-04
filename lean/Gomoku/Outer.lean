import Gomoku.First
import Gomoku.Plan
import Gomoku.Supports

namespace Gomoku
open Lean

opaque openings : List Opening := ((Json.parse (include_str "../data/choices.json")).bind
  (fun j => j.getObjValAs? (List Opening) "plans")).toOption.getD []

def withoutLeaves := openings.filter (fun o => o.cases.all fun c => c.mode != 4)

set_option maxHeartbeats 0 in
theorem outerChecked : withoutLeaves.all (Opening.check supports []) = true := by decide +native

def checkedFirst (os : List Opening) (fs : List Leaf) (hs : ∀ e ∈ fs, Leaf.Won e)
    (ok : os.all (Opening.check supports fs) = true) : List FirstCase :=
  os.attach.map fun ⟨o,ho⟩ => ⟨o.p, Opening.sound (fun _ hm => support_ok hm) hs (List.all_eq_true.mp ok o ho)⟩

def outerFirst := checkedFirst withoutLeaves [] (by simp) outerChecked

def axis20 : List Int := (List.range 41).map fun (i : Nat) => (i : Int) - 20
def square20 : List Cell := axis20.flatMap fun x => axis20.map fun y => (x,y)

private theorem axis20_complete {x : Int} (lo : -20 ≤ x) (hi : x ≤ 20) : x ∈ axis20 := by
  apply List.mem_map.mpr
  refine ⟨(x+20).toNat, List.mem_range.mpr (by omega), ?_⟩
  omega

theorem square20_complete {p : Cell} (h : Box 20 p) : p ∈ square20 := by
  obtain ⟨x,y⟩ := p
  obtain ⟨xl,xh,yl,yh⟩ := h
  exact List.mem_flatMap.mpr ⟨x,axis20_complete xl xh,List.mem_map.mpr ⟨y,axis20_complete yl yh,rfl⟩⟩

set_option maxHeartbeats 0 in
private theorem outerCoverage : (square20.all fun q =>
    decide (Box 10 q) || (firstPoints outerFirst).contains q) = true := by decide +native

theorem beyondTen {p : Cell} (h : ¬Box 10 p) : FirstWin p := by
  by_cases big : Box 20 p
  · apply useFirst (cs := outerFirst)
    have ok := List.all_eq_true.mp outerCoverage p (square20_complete big)
    simpa [h] using ok
  · exact firstFar big

end Gomoku

