import Gomoku.Support

namespace Gomoku
open Lean

structure Leaf where
  d : Cell
  p : Cell
  q : Cell
  deriving DecidableEq, Inhabited, FromJson

def Leaf.Won (e : Leaf) : Prop :=
  e.p ∉ [(0,0),e.d] → e.q ∉ [(0,0),e.d] →
    BlackWins .black (stones [(0,0),e.d]) (stones [e.p,e.q])

structure ReplyChoice where
  q : Cell
  mode : Nat
  idx : Nat
  edges : List (Cell × Cell)
  deriving FromJson, Inhabited

structure Opening where
  p : Cell
  d : Cell
  default : Nat
  cases : List ReplyChoice
  deriving FromJson, Inhabited

def Support.forPair (s : Support) (p q : Cell) (edges : List (Cell × Cell)) : Bool :=
  (s.w == [p] && !s.zone.contains q) || (s.w == [q] && !s.zone.contains p) ||
  (s.w.isEmpty && ((!s.zone.contains p && !s.zone.contains q && !(neighbors.contains (relative p q))) ||
    (!edges.isEmpty && validEdges s.zone p q edges)))

private theorem containsFalse {ps : List Cell} {p : Cell} : ps.contains p = false ↔ p ∉ ps := by simp

theorem Support.forPair_sound {s : Support} {p q es b} (ok : s.check b = true)
    (h : s.forPair p q es = true) (hp : p ∉ s.board) (hq : q ∉ s.board) (ne : p ≠ q) :
    BlackWins .black (stones s.board) (stones [p,q]) := by
  simp only [forPair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    containsFalse,List.isEmpty_iff] at h
  rcases h with ((⟨w,c⟩ | ⟨w,c⟩) | ⟨w,(⟨⟨cp,cq⟩,far⟩ | ⟨_,valid⟩)⟩)
  · exact s.single ok w c hp hq
  · rw [swapWhite p q]; exact s.single ok w c hq hp
  · exact s.apart ok w cp cq hp hq ne far
  · exact s.pair ok w valid hp hq

def ReplyChoice.check (rs : List Support) (fs : List Leaf) (p d : Cell) (c : ReplyChoice) : Bool :=
  if c.mode == 4 then fs[c.idx]?.any (fun e => decide (e = ⟨d,p,c.q⟩))
  else rs[c.idx]?.any (fun s => s.d == d && s.forPair p c.q c.edges)

theorem ReplyChoice.sound {rs fs p d c}
    (supports : ∀ s ∈ rs, ∃ b, Support.check b s = true) (leaves : ∀ e ∈ fs, Leaf.Won e)
    (check : ReplyChoice.check rs fs p d c = true)
    (hp : p ∉ [(0,0),d]) (hq : c.q ∉ [(0,0),d]) (ne : p ≠ c.q) :
    BlackWins .black (stones [(0,0),d]) (stones [p,c.q]) := by
  unfold ReplyChoice.check at check
  split at check
  · cases h : fs[c.idx]? with
    | none => simp [h] at check
    | some e =>
      have eq : e = ⟨d,p,c.q⟩ := by simpa [h] using check
      have win := leaves e (List.mem_of_getElem? h)
      subst e; exact win hp hq
  · cases h : rs[c.idx]? with
    | none => simp [h] at check
    | some s =>
      simp only [h,Option.any_some,Bool.and_eq_true,beq_iff_eq] at check
      obtain ⟨b,ok⟩ := supports s (List.mem_of_getElem? h)
      obtain ⟨rfl,good⟩ := check
      exact s.forPair_sound ok good hp hq ne

def Support.exceptional (s : Support) (p : Cell) : List Cell :=
  if s.w.isEmpty then s.zone ++ neighbors.map (shift p) else s.zone

def Opening.validDefault (o : Opening) (s : Support) : Bool :=
  s.d == o.d && (s.w == [o.p] || (s.w.isEmpty && !s.zone.contains o.p)) &&
  (s.exceptional o.p).all fun q => ([(0,0),o.d,o.p] : List Cell).contains q ||
    (o.cases.map ReplyChoice.q).contains q

def Opening.check (rs : List Support) (fs : List Leaf) (o : Opening) : Bool :=
  o.d != (0,0) && o.p != o.d && o.p != (0,0) &&
  rs[o.default]?.any o.validDefault && o.cases.all (ReplyChoice.check rs fs o.p o.d)

private theorem defaultWin {o : Opening} {s : Support} {q : Cell} {b : Book}
    (ok : s.check b = true) (hd : s.d = o.d)
    (available : s.w = [o.p] ∨ (s.w = [] ∧ o.p ∉ s.zone))
    (outside : q ∉ s.exceptional o.p) (hp : o.p ∉ [(0,0),o.d])
    (hq : q ∉ [(0,0),o.d]) (ne : o.p ≠ q) :
    BlackWins .black (stones [(0,0),o.d]) (stones [o.p,q]) := by
  rw [← hd] at hp hq ⊢
  rcases available with w | ⟨w,cp⟩
  · exact s.single ok w (by simpa [Support.exceptional,w] using outside) hp hq
  · simp only [Support.exceptional,w,List.isEmpty_nil,ite_true,List.mem_append,not_or] at outside
    apply s.apart ok w cp outside.1 hp hq ne
    exact fun h => outside.2 (mem_shift.mpr h)

theorem Opening.sound {rs fs o}
    (supports : ∀ s ∈ rs, ∃ b, Support.check b s = true) (leaves : ∀ e ∈ fs, Leaf.Won e)
    (check : Opening.check rs fs o = true) :
    BlackWins .black (stones [(0,0)]) (stones [o.p]) := by
  simp only [Opening.check,Bool.and_eq_true,bne_iff_ne] at check
  obtain ⟨⟨⟨⟨d0,pd⟩,p0⟩,someDefault⟩,casesOK⟩ := check
  cases h : rs[o.default]? with
  | none => simp [h] at someDefault
  | some s =>
    simp only [h,Option.any_some,validDefault,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,
      List.isEmpty_iff,Bool.not_eq_true',containsFalse] at someDefault
    obtain ⟨⟨hd,available⟩,covered⟩ := someDefault
    obtain ⟨b,ok⟩ := supports s (List.mem_of_getElem? h)
    apply BlackWins.play o.d (by simpa [stones] using d0) (by simpa [stones] using pd.symm)
    have blades : add o.d (stones [(0,0)]) = stones [(0,0),o.d] := by
      funext x; simp [add,stones,or_comm]
    rw [blades]
    apply BlackWins.reply
    · intro q _ _; rw [← stones_cons]; exact shortBoard (by simp)
    · intro q hb hw; rw [← stones_cons,swapWhite q o.p]
      have hp : o.p ∉ [(0,0),o.d] := by simp [p0,pd]
      have ne : o.p ≠ q := fun e => hw (List.mem_singleton.mpr e.symm)
      by_cases exceptional : q ∈ s.exceptional o.p
      · have allowed : q ∉ [(0,0),o.d,o.p] := by
          intro hh
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
          rcases hh with eq | eq | eq
          · exact hb (by simp [stones,eq])
          · exact hb (by simp [stones,eq])
          · exact ne eq.symm
        have chosen := List.all_eq_true.mp covered q exceptional
        simp only [Bool.or_eq_true,List.contains_iff_mem] at chosen
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (chosen.resolve_left allowed)
        exact ReplyChoice.sound supports leaves (List.all_eq_true.mp casesOK c hc) hp hb ne
      · exact defaultWin ok hd available exceptional hp hb ne

end Gomoku

