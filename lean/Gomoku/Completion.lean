import Gomoku.Outer
import Gomoku.Batch

namespace Gomoku
open Lean

private opaque links : List Link := ((Json.parse (include_str "../data/links.json")).bind
  (fromJson? (α := List Link))).toOption.getD []

private def facts := links.map Link.toLeaf

set_option maxHeartbeats 0 in
private theorem linksValid : links.all (Link.check Leaves.catalogue) = true := by decide +native

set_option maxHeartbeats 0 in
private theorem openingsValid : openings.all (Opening.check supports facts) = true := by decide +native

private def finitePoints := openings.flatMap fun o => firstImages o.p

set_option maxHeartbeats 0 in
private theorem allFinite : (square20.all fun q =>
    q == (0,0) || central24.contains q || finitePoints.contains q) = true := by decide +native

theorem exteriorOfCatalogue (allWon : Leaves.AllWon Leaves.catalogue)
    {p : Cell} (legal : p ≠ (0,0)) (outside : p ∉ central24) : FirstWin p := by
  by_cases finite : Box 20 p
  · have covered := List.all_eq_true.mp allFinite p (square20_complete finite)
    simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at covered
    have member : p ∈ finitePoints := covered.resolve_left (fun h => h.elim legal outside)
    obtain ⟨o,ho,trans⟩ := List.mem_flatMap.mp member
    have leaves : ∀ e ∈ facts, Leaf.Won e := by
      intro e he
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
      exact Link.sound allWon (List.all_eq_true.mp linksValid l hl)
    exact firstImage (Opening.sound (fun _ hm => support_ok hm) leaves
      (List.all_eq_true.mp openingsValid o ho)) trans
  · exact firstFar finite

theorem emptyFromFirst (wins : ∀ p : Cell, p ≠ (0,0) → FirstWin p) : EmptyBlackWin := by
  apply BlackWins.play (0,0) (by simp [stones]) (by simp [stones])
  rw [← stones_cons]
  apply BlackWins.reply
  · intro p _ _; rw [← stones_cons]; exact shortBoard (by simp)
  · intro p hb _; rw [← stones_cons]; exact wins p (by simpa [stones] using hb)

end Gomoku

