import Gomoku.Plan

namespace Gomoku
open Lean

structure Base where
  whiteTurn : Bool
  b : List Cell
  w : List Cell
  deriving FromJson, Inhabited, DecidableEq

def Base.turn (s : Base) := if s.whiteTurn then Turn.white else Turn.black
def Base.Won (s : Base) := BlackWins s.turn (stones s.b) (stones s.w)

structure BaseRow extends Base where
  root : Nat
  fuel : Nat
  deriving Inhabited

instance : FromJson BaseRow where
  fromJson? j := do return ⟨← fromJson? j,← j.getObjValAs? Nat "root",← j.getObjValAs? Nat "fuel"⟩

def BaseRow.check (book : Book) (r : BaseRow) : Bool :=
  r.b.all (fun p => !r.w.contains p) &&
    replay book.nodes r.fuel r.root r.toBase.turn r.b r.w [] []

theorem BaseRow.sound {book : Book} {r : BaseRow} (ok : r.check book = true) : r.toBase.Won := by
  simp only [check,Bool.and_eq_true] at ok
  exact certificate ok.2 (fun p hp => by simpa using List.all_eq_true.mp ok.1 p hp)

def pullBases (rs : List BaseRow) : List Base := rs.map BaseRow.toBase

theorem allBases {rs : List BaseRow} {book : Book} (h : rs.all (BaseRow.check book) = true) :
    ∀ s ∈ pullBases rs, Base.Won s := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  exact BaseRow.sound (List.all_eq_true.mp h r hr)

instance : FromJson Frame where
  fromJson? j := do return ⟨← j.getObjValAs? Bool "swap",← j.getObjValAs? Bool "flipX",
    ← j.getObjValAs? Bool "flipY", ← j.getObjValAs? Cell "origin"⟩

structure Link extends Leaf where
  idx : Nat
  frame : Frame
  third : Option Cell

instance : FromJson Link where
  fromJson? j := do return ⟨← fromJson? j,← j.getObjValAs? Nat "idx",← j.getObjValAs? Frame "frame",
    ← j.getObjValAs? (Option Cell) "third"⟩

def sameCells (a b : List Cell) : Bool := a.all b.contains && b.all a.contains

def Link.check (bs : List Base) (l : Link) : Bool :=
  bs[l.idx]?.any fun s =>
    let b := [(0,0),l.d]
    let w := [l.p,l.q]
    let moved := s.b.map l.frame.apply
    sameCells (s.w.map l.frame.apply) w && match l.third with
      | none => !s.whiteTurn && sameCells moved b
      | some t => s.whiteTurn && !b.contains t && !w.contains t && sameCells moved (t :: b)

theorem Link.sound {bs : List Base} {l : Link} (wins : ∀ s ∈ bs, Base.Won s)
    (ok : l.check bs = true) : l.toLeaf.Won := by
  intro _ _
  unfold check at ok
  cases h : bs[l.idx]? with
  | none => simp [h] at ok
  | some s =>
    simp only [h,Option.any_some,Bool.and_eq_true] at ok
    obtain ⟨white,black⟩ := ok
    have win := l.frame.board (wins s (List.mem_of_getElem? h))
    cases ht : l.third with
    | none =>
      simp only [ht,Bool.and_eq_true,Bool.not_eq_true'] at black
      rw [show s.turn = .black by simp [Base.turn,black.1]] at win
      exact reorder win black.2 white
    | some t =>
      simp only [ht,Bool.and_eq_true,Bool.not_eq_true'] at black
      obtain ⟨⟨⟨turn,nb⟩,nw⟩,cells⟩ := black
      rw [show s.turn = .white by simp [Base.turn,turn]] at win
      apply BlackWins.play t (by simpa [stones] using nb) (by simpa [stones] using nw)
      rw [← stones_cons]
      exact reorder win cells white

end Gomoku

