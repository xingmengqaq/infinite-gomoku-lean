import Std

namespace Gomoku

abbrev Cell := Int × Int
abbrev Stones := Cell → Prop

def directions : List Cell :=
  [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1)]
def steps : List Int := [0, 1, 2, 3, 4]
def offset (a d : Cell) (i : Int) : Cell := (a.1 + i * d.1, a.2 + i * d.2)
def line (a d : Cell) : List Cell := steps.map (offset a d)

/-- Five successive cells of an axis or diagonal. A longer line contains such a segment. -/
def Five (s : Stones) : Prop := ∃ a d, d ∈ directions ∧ ∀ p ∈ line a d, s p

def add (p : Cell) (s : Stones) : Stones := fun x => x = p ∨ s x
def stones (ps : List Cell) : Stones := fun x => x ∈ ps

inductive Turn where | black | white
  deriving DecidableEq, Repr

/-- A well-founded winning strategy. White quantifies over all empty cells of ℤ².
    The White clause rules out an earlier White five on every played branch. -/
inductive BlackWins : Turn → Stones → Stones → Prop where
  | win {b w : Stones} (q : Cell) (hb : ¬ b q) (hw : ¬ w q)
      (five : Five (add q b)) : BlackWins .black b w
  | play {b w : Stones} (q : Cell) (hb : ¬ b q) (hw : ¬ w q)
      (next : BlackWins .white (add q b) w) : BlackWins .black b w
  | reply {b w : Stones}
      (safe : ∀ q, ¬ b q → ¬ w q → ¬ Five (add q w))
      (next : ∀ q, ¬ b q → ¬ w q → BlackWins .black b (add q w)) : BlackWins .white b w

def EmptyBlackWin : Prop := BlackWins .black (stones []) (stones [])

theorem stones_cons (p : Cell) (ps : List Cell) : stones (p :: ps) = add p (stones ps) := by
  funext q
  exact propext List.mem_cons

def windows (p : Cell) : List (Cell × Cell) :=
  directions.flatMap fun d => steps.map fun i => (offset p d (-i), d)

theorem window_of_mem {p a d : Cell} (hd : d ∈ directions) (h : p ∈ line a d) :
    (a,d) ∈ windows p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  apply List.mem_flatMap.mpr
  refine ⟨d, hd, List.mem_map.mpr ⟨i, hi, ?_⟩⟩
  rcases a with ⟨x,y⟩
  simp [offset, Int.neg_mul] <;> omega

theorem direction_of_window {p a d : Cell} (h : (a,d) ∈ windows p) : d ∈ directions := by
  obtain ⟨d', hd, h'⟩ := List.mem_flatMap.mp h
  obtain ⟨_, _, e⟩ := List.mem_map.mp h'
  cases e
  exact hd

theorem line_nodup (a d : Cell) (hd : d ∈ directions) : (line a d).Nodup := by
  rcases a with ⟨x,y⟩
  simp [directions] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [line, steps, offset, List.nodup_cons, Prod.mk.injEq] <;> omega

@[simp] theorem line_length (a d : Cell) : (line a d).length = 5 := by
  simp [line, steps]

end Gomoku
