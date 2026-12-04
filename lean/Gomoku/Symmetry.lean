import Gomoku.Game

namespace Gomoku

/-- Apply an optional coordinate swap, two axis reflections, and a translation. -/
structure Frame where
  swap : Bool := false
  flipX : Bool := false
  flipY : Bool := false
  origin : Cell := (0,0)
  deriving Repr, Inhabited

private def sign (neg : Bool) (i : Int) : Int := if neg then -i else i
private def exchange (sw : Bool) (p : Cell) : Cell := if sw then (p.2,p.1) else p
def Frame.linear (f : Frame) (p : Cell) : Cell :=
  let v := exchange f.swap p
  (sign f.flipX v.1, sign f.flipY v.2)
def Frame.apply (f : Frame) (p : Cell) : Cell :=
  (f.origin.1 + (f.linear p).1, f.origin.2 + (f.linear p).2)

def Frame.inverse (f : Frame) : Frame :=
  let g : Frame := ⟨f.swap, if f.swap then f.flipY else f.flipX,
                    if f.swap then f.flipX else f.flipY, (0,0)⟩
  {g with origin := g.linear (-f.origin.1, -f.origin.2)}

theorem Frame.invert (f : Frame) (p : Cell) : f.inverse.apply (f.apply p) = p := by
  rcases f with ⟨s,x,y,a,b⟩; rcases p with ⟨u,v⟩
  cases s <;> cases x <;> cases y <;> simp [inverse, apply, linear, sign, exchange] <;> omega

theorem Frame.uninvert (f : Frame) (p : Cell) : f.apply (f.inverse.apply p) = p := by
  rcases f with ⟨s,x,y,a,b⟩; rcases p with ⟨u,v⟩
  cases s <;> cases x <;> cases y <;> simp [inverse, apply, linear, sign, exchange] <;> omega

theorem Frame.inject (f : Frame) {p q : Cell} (e : f.apply p = f.apply q) : p = q := by
  simpa [invert] using congrArg f.inverse.apply e

theorem Frame.dir (f : Frame) {d : Cell} (h : d ∈ directions) : f.linear d ∈ directions := by
  rcases f with ⟨s,x,y,o⟩
  simp [directions] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases s <;> cases x <;> cases y <;> simp +decide [linear, sign, exchange, directions]

theorem Frame.step (f : Frame) (a d : Cell) (i : Int) :
    f.apply (offset a d i) = offset (f.apply a) (f.linear d) i := by
  rcases f with ⟨s,x,y,o⟩; rcases a with ⟨u,v⟩; rcases d with ⟨du,dv⟩
  cases s <;> cases x <;> cases y <;>
    simp [apply, linear, sign, exchange, offset, Int.mul_neg] <;> omega

def Frame.image (f : Frame) (s : Stones) : Stones := fun p => s (f.inverse.apply p)

theorem Frame.five (f : Frame) {s : Stones} (h : Five s) : Five (f.image s) := by
  obtain ⟨a,d,hd,hs⟩ := h
  refine ⟨f.apply a, f.linear d, f.dir hd, ?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  simp only [image, ← step, invert]
  exact hs _ (List.mem_map.mpr ⟨i,hi,rfl⟩)

theorem Frame.reflectFive (f : Frame) {s : Stones} (h : Five (f.image s)) : Five s := by
  obtain ⟨a,d,hd,hs⟩ := h
  refine ⟨f.inverse.apply a, f.inverse.linear d, f.inverse.dir hd, ?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  rw [← step]
  exact hs _ (List.mem_map.mpr ⟨i,hi,rfl⟩)

theorem Frame.image_add (f : Frame) (p : Cell) (s : Stones) :
    f.image (add p s) = add (f.apply p) (f.image s) := by
  funext q; apply propext
  have eq : f.inverse.apply q = p ↔ q = f.apply p :=
    ⟨fun e => by simpa [uninvert] using congrArg f.apply e, fun e => e ▸ f.invert p⟩
  simp [image, add, eq]

theorem Frame.image_stones (f : Frame) (ps : List Cell) :
    f.image (stones ps) = stones (ps.map f.apply) := by
  induction ps with
  | nil => funext v; simp [image, stones]
  | cons p ps ih => simp only [List.map_cons, stones_cons, image_add, ih]

theorem Frame.win (f : Frame) {t b w} (h : BlackWins t b w) :
    BlackWins t (f.image b) (f.image w) := by
  induction h with
  | win p hb hw wins =>
    exact .win (f.apply p) (by simpa [image, invert] using hb)
      (by simpa [image, invert] using hw) (image_add f _ _ ▸ f.five wins)
  | play p hb hw _ ih =>
    exact .play (f.apply p) (by simpa [image, invert] using hb)
      (by simpa [image, invert] using hw) (image_add f _ _ ▸ ih)
  | reply safe _ ih =>
    apply BlackWins.reply
    · intro q hb hw won
      apply safe (f.inverse.apply q) hb hw
      apply f.reflectFive
      simpa only [image_add, uninvert] using won
    · intro q hb hw
      simpa only [image_add, uninvert] using ih (f.inverse.apply q) hb hw

theorem Frame.board (f : Frame) {b w : List Cell} {t}
    (win : BlackWins t (stones b) (stones w)) :
    BlackWins t (stones (b.map f.apply)) (stones (w.map f.apply)) := by
  simpa only [image_stones] using f.win win

end Gomoku
