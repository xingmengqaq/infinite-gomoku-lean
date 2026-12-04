import Gomoku.Game

namespace Gomoku

/-- The i-th unnamed White stone is known to avoid its own finite list of cells. -/
inductive Fits : List (List Cell) → List Cell → Prop where
  | nil : Fits [] []
  | cons {ban bans q qs} (outside : q ∉ ban) (rest : Fits bans qs) :
      Fits (ban :: bans) (q :: qs)

theorem Fits.length_eq {bans qs} (h : Fits bans qs) : bans.length = qs.length := by
  induction h <;> simp_all

theorem Fits.misses {bans qs} (h : Fits bans qs) {p : Cell}
    (blocked : ∀ ban ∈ bans, p ∈ ban) : p ∉ qs := by
  induction h with
  | nil => simp
  | cons outside _ ih =>
    simp only [List.mem_cons, not_or]
    exact ⟨fun e => outside (e ▸ blocked _ (.head _)),
           ih (fun ban hb => blocked ban (.tail _ hb))⟩

/-- Enumerate injections of the missing cells into distinct unnamed White turns. -/
def canSupply (holes : List Cell) : List (List Cell) → Bool
  | [] => holes.isEmpty
  | ban :: rest =>
    if holes.length > rest.length + 1 then false
    else canSupply holes rest || holes.any fun q =>
      !(ban.contains q) && canSupply (holes.erase q) rest

theorem canSupply_of_actual {bans qs} (h : Fits bans qs) {holes : List Cell}
    (nd : holes.Nodup) (sub : holes ⊆ qs) : canSupply holes bans = true := by
  induction h generalizing holes with
  | nil =>
    cases holes with
    | nil => rfl
    | cons p _ => exact False.elim (List.not_mem_nil (sub (.head _)))
  | @cons ban bans q qs outside rest ih =>
    have le := nd.length_le_of_subset sub
    simp only [List.length_cons, ← rest.length_eq] at le
    simp only [canSupply, ite_eq_right (Nat.not_lt.mpr le), Bool.or_eq_true,
      List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    by_cases member : q ∈ holes
    · right
      refine ⟨q, member, by simpa using outside, ih (nd.sublist List.erase_sublist) ?_⟩
      intro p hp
      rcases List.mem_cons.mp (sub (List.mem_of_mem_erase hp)) with eq | inRest
      · subst p
        exact False.elim (nd.not_mem_erase hp)
      · exact inRest
    · left
      apply ih nd
      intro p hp
      rcases List.mem_cons.mp (sub hp) with rfl | hq
      · exact False.elim (member hp)
      · exact hq

def white (fixed unknown : List Cell) : Stones := fun p => p ∈ fixed ∨ p ∈ unknown

def safeLine (b w : List Cell) (bans : List (List Cell)) (l : List Cell) : Bool :=
  l.any b.contains || !canSupply (l.filter fun p => !w.contains p) bans

def safeWhite (b w : List Cell) (bans : List (List Cell)) : Bool :=
  if w.length + bans.length < 5 then true
  else bans.length < 5 && w.all fun p =>
    (windows p).all fun (a,d) => safeLine b w bans (line a d)

theorem safeWhite_sound {b w bans qs} (fit : Fits bans qs)
    (disjoint : ∀ p ∈ b, ¬ white w qs p) (ok : safeWhite b w bans = true) :
    ¬ Five (white w qs) := by
  rintro ⟨a, d, hd, allWhite⟩
  have nd := line_nodup a d hd
  unfold safeWhite at ok
  split at ok
  next small =>
    have sub : line a d ⊆ w ++ qs := fun p hp => List.mem_append.mpr (allWhite p hp)
    have le := nd.length_le_of_subset sub
    simp [← fit.length_eq] at le
    omega
  next =>
    simp only [Bool.and_eq_true] at ok
    obtain ⟨few, every⟩ := ok
    have few' : bans.length < 5 := by simpa using few
    by_cases meets : ∃ p ∈ line a d, p ∈ w
    · obtain ⟨p, hp, hw⟩ := meets
      have safe := List.all_eq_true.mp (List.all_eq_true.mp every p hw) (a,d) (window_of_mem hd hp)
      have emptyBlack : ((line a d).any b.contains) = false := by
        apply List.any_eq_false.mpr
        intro v hv
        simpa using (fun hb => disjoint v hb (allWhite v hv) : v ∉ b)
      have supplies := canSupply_of_actual fit (nd.sublist (List.filter_sublist ..))
        (holes := (line a d).filter fun v => !w.contains v) (by
          intro v hv
          obtain ⟨hl, notNamed⟩ := List.mem_filter.mp hv
          exact (allWhite v hl).resolve_left (by simpa using notNamed))
      change safeLine b w bans (line a d) = true at safe
      unfold safeLine at safe
      rw [emptyBlack, supplies] at safe
      contradiction
    · have sub : line a d ⊆ qs := fun p hp =>
        (allWhite p hp).resolve_left (fun hw => meets ⟨p, hp, hw⟩)
      have le := nd.length_le_of_subset sub
      simp [← fit.length_eq] at le
      omega

end Gomoku
