import Gomoku.Replay

namespace Gomoku

/-- Black stays in the finite zone. At every White turn the strategy tolerates one
additional White stone anywhere outside it, even if that point is chosen anew. -/
inductive ShadowWin (zone : List Cell) : Turn → Stones → Stones → Prop where
  | win {b w} (p) (inside : p ∈ zone) (hb : ¬ b p) (hw : ¬ w p)
      (five : Five (add p b)) : ShadowWin zone .black b w
  | play {b w} (p) (inside : p ∈ zone) (hb : ¬ b p) (hw : ¬ w p)
      (next : ShadowWin zone .white (add p b) w) : ShadowWin zone .black b w
  | reply {b w}
      (safe : ∀ p, ¬ b p → ¬ w p → ∀ s, s ∉ zone → ¬ Five (add s (add p w)))
      (next : ∀ p, ¬ b p → ¬ w p → ShadowWin zone .black b (add p w)) :
      ShadowWin zone .white b w

private theorem Fits.snoc {bs qs} (h : Fits bs qs) {z : List Cell} {s : Cell} (hs : s ∉ z) :
    Fits (bs ++ [z]) (qs ++ [s]) := by
  induction h with
  | nil => exact .cons hs .nil
  | cons head _ ih => exact .cons head ih

private theorem shadowWhite (p s : Cell) (w qs : List Cell) :
    white w (p :: (qs ++ [s])) = add s (add p (white w qs)) := by
  funext x; apply propext; simp [add, white]; grind

theorem replay_shadow {arena fuel ref t b w bans qs zone}
    (ok : replay arena fuel ref t b w (bans ++ [zone]) [] = true)
    (fit : Fits bans qs) (disj : ∀ p ∈ b, ¬ white w qs p) (inside : b ⊆ zone) :
    ShadowWin zone t (stones b) (white w qs) := by
  induction fuel generalizing ref t b w bans qs with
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
          have pz : p ∈ zone := by simpa using List.all_eq_true.mp allBans zone (by simp)
          have bFree : p ∉ b := by simpa using hb
          have wFree : ¬ white w qs p := by
            intro hit
            rcases hit with named | ghost
            · exact (by simpa using hw : p ∉ w) named
            · apply fit.misses _ ghost
              intro ban h
              simpa using List.all_eq_true.mp allBans ban (List.mem_append_left _ h)
          rcases next with won | next
          · exact .win p pz bFree wFree (stones_cons p b ▸ winsAt_sound won)
          · cases child with
            | none => contradiction
            | some c =>
              apply ShadowWin.play p pz bFree wFree
              change ShadowWin zone .white (add p (stones b)) (white w qs)
              rw [← stones_cons]
              exact ih next fit (by simpa using And.intro wFree disj)
                (by simpa using And.intro pz inside)
      | defend other named =>
        cases t with
        | black => simp [replay, hn] at ok
        | white =>
          simp only [replay, hn, Bool.and_eq_true, List.append_nil] at ok
          obtain ⟨⟨safe, outside⟩, casesOk⟩ := ok
          apply ShadowWin.reply
          · intro p hb _ s hs
            rw [← shadowWhite]
            apply safeWhite_sound (.cons (by simp) (fit.snoc hs)) _ safe
            intro x mem
            rw [shadowWhite]
            change ¬ (x = s ∨ x = p ∨ white w qs x)
            exact fun h => h.elim (fun e => hs (e ▸ inside mem))
              (fun k => k.elim (fun e => hb (e ▸ mem)) (disj x mem))
          · intro p hb hw
            have legal : ∀ x ∈ b, ¬ add p (white w qs) x := by
              intro x mem h
              exact h.elim (fun e => hb (e ▸ mem)) (disj x mem)
            by_cases h : p ∈ named.map Prod.fst
            · obtain ⟨⟨p',i⟩, mem, eq⟩ := List.mem_map.mp h
              change p' = p at eq
              subst p'
              have branch := List.all_eq_true.mp casesOk (p,i) mem
              have hwb : p ∉ w := fun hp => hw (Or.inl hp)
              have hbb : p ∉ b := hb
              simp [hbb, hwb] at branch
              rw [← white_fixed]
              exact ih branch fit (white_fixed p w qs ▸ legal) inside
            · rw [← white_unnamed]
              exact ih (bans := named.map Prod.fst :: bans) outside (.cons h fit)
                (white_unnamed p w qs ▸ legal) inside

end Gomoku
