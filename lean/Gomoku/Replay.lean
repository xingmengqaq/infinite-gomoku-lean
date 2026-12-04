import Gomoku.Safety

namespace Gomoku

inductive Node where
  | attack (atCell : Cell) (next : Option Nat)
  | defend (other : Nat) (named : List (Cell × Nat))
  deriving Inhabited

def noStone (b w : List Cell) (bans : List (List Cell)) (p : Cell) : Bool :=
  !b.contains p && !w.contains p && bans.all (·.contains p)

def winsAt (p : Cell) (b : List Cell) : Bool :=
  (windows p).any fun (a,d) => (line a d).all b.contains

theorem winsAt_sound {p b} (h : winsAt p b = true) : Five (stones b) := by
  obtain ⟨⟨a,d⟩, mem, ok⟩ := List.any_eq_true.mp h
  exact ⟨a, d, direction_of_window mem, fun x hx => by
    simpa [stones] using List.all_eq_true.mp ok x hx⟩

def replay (arena : Array Node) :
    Nat → Nat → Turn → List Cell → List Cell → List (List Cell) → List Cell → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel+1, ref, turn, b, w, bans, excluded =>
    match arena[ref]?, turn with
    | some (.attack p next), .black =>
      noStone b w bans p && (winsAt p (p :: b) || (match next with
        | none => false
        | some child => replay arena fuel child .white (p :: b) w bans []))
    | some (.defend other named), .white =>
      safeWhite b w (excluded :: bans) &&
      replay arena fuel other .black b w ((named.map Prod.fst ++ excluded) :: bans) [] &&
      named.all (fun (p,i) => b.contains p || w.contains p || excluded.contains p ||
        replay arena fuel i .black b (p :: w) bans [])
    | _, _ => false

def AfterWhite (b w : Stones) (p : Cell) : Prop :=
  ¬ Five (add p w) ∧ BlackWins .black b (add p w)

def Solved (t : Turn) (excluded : List Cell) (b w : Stones) : Prop :=
  match t with
  | .black => BlackWins .black b w
  | .white => ∀ p, p ∉ excluded → ¬ b p → ¬ w p → AfterWhite b w p

theorem solved_ordinary {t b w} (h : Solved t [] b w) : BlackWins t b w := by
  cases t with
  | black => exact h
  | white =>
    exact .reply (fun p hb hw => (h p (by simp) hb hw).1)
      (fun p hb hw => (h p (by simp) hb hw).2)

theorem white_fixed (p) (w qs : List Cell) : white (p :: w) qs = add p (white w qs) := by
  funext x; apply propext; simp [white, add, or_assoc]

theorem white_unnamed (p) (w qs : List Cell) : white w (p :: qs) = add p (white w qs) := by
  funext x; apply propext; simp [white, add, or_left_comm]

theorem replay_sound {arena fuel ref t b w bans excluded qs}
    (ok : replay arena fuel ref t b w bans excluded = true) (fit : Fits bans qs)
    (disj : ∀ p ∈ b, ¬ white w qs p) : Solved t excluded (stones b) (white w qs) := by
  induction fuel generalizing ref t b w bans excluded qs with
  | zero => simp [replay] at ok
  | succ fuel ih =>
    cases hn : arena[ref]? with
    | none => cases t <;> simp [replay, hn] at ok
    | some n =>
      cases n with
      | attack p child =>
        cases t with
        | white => simp [replay, hn] at ok
        | black =>
          simp only [replay, hn, noStone, Bool.and_eq_true, Bool.or_eq_true] at ok
          obtain ⟨⟨⟨hb, hw⟩, allBans⟩, next⟩ := ok
          have bFree : p ∉ b := by simpa using hb
          have wFree : ¬ white w qs p := by
            intro hit
            rcases hit with named | ghost
            · exact (by simpa using hw : p ∉ w) named
            · exact fit.misses (fun ban h => by simpa using List.all_eq_true.mp allBans ban h) ghost
          rcases next with won | next
          · exact .win p bFree wFree (stones_cons p b ▸ winsAt_sound won)
          · cases child with
            | none => contradiction
            | some c =>
              have legal : ∀ x ∈ p :: b, ¬ white w qs x := by
                intro x h
                rcases List.mem_cons.mp h with rfl | mem
                · exact wFree
                · exact disj _ mem
              exact .play p bFree wFree (stones_cons p b ▸ solved_ordinary (ih next fit legal))
      | defend other named =>
        cases t with
        | black => simp [replay, hn] at ok
        | white =>
          simp only [replay, hn, Bool.and_eq_true] at ok
          obtain ⟨⟨safe, outside⟩, casesOk⟩ := ok
          intro p permitted hb hw
          have legal : ∀ x ∈ b, ¬ add p (white w qs) x := by
            intro x mem hit
            rcases hit with rfl | hit
            · exact hb mem
            · exact disj _ mem hit
          constructor
          · rw [← white_unnamed]
            exact safeWhite_sound (.cons permitted fit) (white_unnamed p w qs ▸ legal) safe
          · by_cases h : p ∈ named.map Prod.fst
            · obtain ⟨⟨p',i⟩, mem, eq⟩ := List.mem_map.mp h
              change p' = p at eq
              subst p'
              have branch := List.all_eq_true.mp casesOk (p,i) mem
              have hwb : p ∉ w := fun hp => hw (Or.inl hp)
              have hbb : p ∉ b := hb
              simp [hbb, hwb, permitted] at branch
              rw [← white_fixed]
              exact ih branch fit (white_fixed p w qs ▸ legal)
            · rw [← white_unnamed]
              have fresh : p ∉ named.map Prod.fst ++ excluded := by simp [h, permitted]
              exact ih outside (.cons fresh fit) (white_unnamed p w qs ▸ legal)

theorem certificate {arena fuel ref t b w} (ok : replay arena fuel ref t b w [] [] = true)
    (disj : ∀ p ∈ b, p ∉ w) : BlackWins t (stones b) (stones w) := by
  have h := solved_ordinary (replay_sound ok Fits.nil (qs := []) (by simpa [white] using disj))
  have e : white w [] = stones w := by funext x; simp [white, stones]
  rwa [e] at h

end Gomoku
