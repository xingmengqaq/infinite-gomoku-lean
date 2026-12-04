import Gomoku.Far

namespace Gomoku

open Lean

structure Support where
  d : Cell
  w : List Cell
  zone : List Cell
  root : Nat
  fuel : Nat
  deriving FromJson, Inhabited

def Support.board (s : Support) : List Cell := [(0,0),s.d]

def Support.check (b : Book) (s : Support) : Bool :=
  s.board.all s.zone.contains && replay b.nodes s.fuel s.root .black s.board s.w [s.zone] []

theorem Support.single {s : Support} {b : Book} (ok : s.check b = true) {p q : Cell}
    (w : s.w = [p]) (outside : q ∉ s.zone) (hp : p ∉ s.board) (hq : q ∉ s.board) :
    BlackWins .black (stones s.board) (stones [p,q]) := by
  simp only [Support.check,Bool.and_eq_true] at ok
  have replayed := ok.2
  rw [w] at replayed
  have good := replay_sound (qs := [q]) replayed (.cons outside .nil) (by
    intro x hx
    simp only [white,List.mem_singleton]
    exact not_or.mpr ⟨fun e => hp (e ▸ hx),fun e => hq (e ▸ hx)⟩)
  have e : white [p] [q] = stones [p,q] := by funext x; simp [white,stones]
  exact e ▸ good

theorem Support.shadow {s : Support} {b : Book} (ok : s.check b = true) (w : s.w = []) :
    ShadowWin s.zone .black (stones s.board) (stones []) := by
  simp only [Support.check,Bool.and_eq_true] at ok
  obtain ⟨inside,replayed⟩ := ok
  rw [w] at replayed
  have h := replay_shadow (bans := []) (qs := []) replayed Fits.nil (by simp [white])
    (fun x hx => by simpa using List.all_eq_true.mp inside x hx)
  have e : white [] [] = stones [] := by funext x; simp [white,stones]
  exact e ▸ h

private theorem apartRegion {p q : Cell} (h : p ≠ q) (apart : relative p q ∉ neighbors) :
    (twoGuard p q h).g.region = [p,q] := by
  simp [twoGuard,apart]
  rfl

theorem Support.apart {s : Support} {b : Book} (ok : s.check b = true) {p q : Cell}
    (empty : s.w = []) (cp : p ∉ s.zone) (cq : q ∉ s.zone)
    (hb : p ∉ s.board) (hq : q ∉ s.board) (ne : p ≠ q) (apart : relative p q ∉ neighbors) :
    BlackWins .black (stones s.board) (stones [p,q]) := by
  apply twoHidden (s.shadow ok empty) (twoGuard p q ne) _ hb hq
  rw [apartRegion ne apart]
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact cp
  · exact List.mem_singleton.mp h ▸ cq

def validEdges (zone : List Cell) (p q : Cell) (edges : List (Cell × Cell)) : Bool :=
  let s : MatchPlan := ⟨[p,q],edges⟩
  s.valid && s.paired.all (fun x => x != p && x != q) &&
    s.region.all (fun x => !zone.contains x)

theorem Support.pair {s : Support} {b : Book} (ok : s.check b = true) {p q : Cell} {edges}
    (empty : s.w = []) (edgesOK : validEdges s.zone p q edges = true)
    (hp : p ∉ s.board) (hq : q ∉ s.board) : BlackWins .black (stones s.board) (stones [p,q]) := by
  let m : MatchPlan := ⟨[p,q],edges⟩
  change (m.valid && m.paired.all _ && m.region.all _) = true at edgesOK
  simp only [Bool.and_eq_true] at edgesOK
  obtain ⟨⟨valid,clear⟩,zone⟩ := edgesOK
  let g := m.guard valid
  apply (s.shadow ok empty).guard g (fun x hx => by simpa using List.all_eq_true.mp zone x hx)
    (fun _ h => h) (fun _ h => False.elim (List.not_mem_nil h)) (fun _ h => .inl h)
  · intro x hx; exact .inr (List.mem_append_left _ hx)
  · intro x hx hw
    rcases List.mem_cons.mp hw with rfl | h
    · exact hp hx
    · exact hq (List.mem_singleton.mp h ▸ hx)
  · intro x hx
    right
    have c := List.all_eq_true.mp clear x hx
    have d := List.all_eq_true.mp clear (g.mate x) (g.closed x hx)
    simpa [stones,Bool.and_eq_true,not_or] using And.intro c d

theorem swapWhite (p q : Cell) : stones [p,q] = stones [q,p] := by
  funext x; simp [stones,or_comm]

structure Explicit where
  d : Cell
  p : Cell
  q : Cell
  root : Nat
  fuel : Nat
  deriving FromJson, Inhabited

def Explicit.check (b : Book) (e : Explicit) : Bool :=
  replay b.nodes e.fuel e.root .black [(0,0),e.d] [e.p,e.q] [] []

theorem Explicit.sound {e : Explicit} {b : Book} (ok : e.check b = true)
    (hp : e.p ∉ [(0,0),e.d]) (hq : e.q ∉ [(0,0),e.d]) :
    BlackWins .black (stones [(0,0),e.d]) (stones [e.p,e.q]) := by
  apply certificate ok
  intro x hx hw
  rcases List.mem_cons.mp hw with e | h
  · exact hp (e ▸ hx)
  · exact hq (List.mem_singleton.mp h ▸ hx)

end Gomoku

