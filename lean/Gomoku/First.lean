import Gomoku.Far
import Gomoku.Adjacent
import Gomoku.Orbit11
import Gomoku.Orbit20
import Gomoku.Orbit21
import Gomoku.Orbit30

namespace Gomoku

abbrev FirstWin (p : Cell) := BlackWins .black (stones [(0,0)]) (stones [p])

structure FirstCase where
  point : Cell
  win : FirstWin point

def originFrames : List Frame :=
  [false,true].flatMap fun s => [false,true].flatMap fun x =>
    [false,true].map fun y => ⟨s,x,y,(0,0)⟩

private theorem fixedOrigin {f : Frame} (hf : f ∈ originFrames) : f.apply (0,0) = (0,0) := by
  have check : originFrames.all (fun f => f.apply (0,0) == (0,0)) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp check f hf)

def firstImages (p : Cell) : List Cell := originFrames.map (fun f => f.apply p)

theorem firstImage {p q : Cell} (win : FirstWin p) (hq : q ∈ firstImages p) : FirstWin q := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hq
  simpa only [List.map_cons,List.map_nil,fixedOrigin hf] using f.board win

def firstPoints (cs : List FirstCase) : List Cell :=
  cs.flatMap (fun e => firstImages e.point)

theorem useFirst {cs : List FirstCase} {q : Cell} (hq : q ∈ firstPoints cs) : FirstWin q := by
  obtain ⟨c,_,h⟩ := List.mem_flatMap.mp hq
  exact firstImage c.win h

def centralCases : List FirstCase := [
  ⟨_,adjacentWins⟩, ⟨_,orbit11Wins⟩, ⟨_,orbit20Wins⟩, ⟨_,orbit21Wins⟩, ⟨_,orbit30Wins⟩]

def central24 := (firstPoints centralCases).eraseDups

theorem central24_count : central24.length = 24 := by decide +native

theorem central24_win {p : Cell} (h : p ∈ central24) : FirstWin p := by
  apply useFirst (cs := centralCases)
  simpa only [central24,List.mem_eraseDups] using h

theorem firstFar {p : Cell} (hp : ¬Box 20 p) : FirstWin p := by
  have free : p ∉ horizontal := by
    simp only [horizontal,List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl | rfl) <;> exact hp (by decide)
  apply BlackWins.play (1,0) (by simp [stones]) (by
    intro h
    have eq : (1,0) = p := List.mem_singleton.mp h
    exact free (eq ▸ (by decide : (1,0) ∈ horizontal)))
  have anchor : add (1,0) (stones [(0,0)]) = stones horizontal := by
    funext x; simp [add,stones,horizontal,or_comm]
  rw [anchor]
  apply BlackWins.reply
  · intro q _ _; rw [← stones_cons]; exact shortBoard (by simp)
  · intro q hb hw; rw [← stones_cons]
    have wEq : stones [q,p] = stones [p,q] := by funext x; simp [stones,or_comm]
    rw [wEq]
    exact farPair hp free hb (fun e => hw (List.mem_singleton.mpr e.symm))

end Gomoku

