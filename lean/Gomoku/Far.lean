import Gomoku.Pairing
import Gomoku.OpeningRules

namespace Gomoku

open Lean

def Box (n : Int) (p : Cell) : Prop := -n ≤ p.1 ∧ p.1 ≤ n ∧ -n ≤ p.2 ∧ p.2 ≤ n
instance (n : Int) (p : Cell) : Decidable (Box n p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

abbrev horizontal : List Cell := [(0,0),(1,0)]

structure FarRow where
  w : List Cell
  zone : List Cell
  root : Nat
  fuel : Nat
  deriving FromJson, Inhabited

private def farText := include_str "../data/far-first.json"
private opaque book : Book := (readBook farText).toOption.getD default
private opaque rows : List FarRow := ((Json.parse farText).bind
  (fun j => j.getObjValAs? (List FarRow) "rows")).toOption.getD []

private def verified (r : FarRow) : Bool :=
  horizontal.all r.zone.contains && (r.zone.all fun x => decide (Box 11 x)) &&
  replay book.nodes r.fuel r.root .black horizontal r.w [r.zone] []

private def usable (r : FarRow) (q : Cell) : Bool :=
  (r.w.isEmpty && !r.zone.contains q) || r.w == [q]

private def complete (rs : List FarRow) : Bool :=
  match rs with
  | [] => false
  | r :: _ => r.w.isEmpty && r.zone.all fun q => horizontal.contains q || rs.any (usable · q)

set_option maxHeartbeats 0 in
private theorem farVerified : rows.all verified = true := by decide +native
private theorem farComplete : complete rows = true := by decide +native

private theorem findRow {q} (hq : q ∉ horizontal) : ∃ r ∈ rows, usable r q = true := by
  have ok := farComplete
  cases hr : rows with
  | nil => simp [hr,complete] at ok
  | cons r rs =>
    simp only [hr,complete,Bool.and_eq_true,List.isEmpty_iff] at ok
    by_cases h : q ∈ r.zone
    · have any := List.all_eq_true.mp ok.2 q h
      simpa only [show horizontal.contains q = false by simpa using hq, Bool.false_or,
        List.any_eq_true] using any
    · exact ⟨r,.head _,by simp [usable,ok.1,h]⟩

theorem twoHidden {zone b : List Cell} {p q : Cell}
    (shadow : ShadowWin zone .black (stones b) (stones []))
    (guard : TwoGuard p q) (sep : ∀ x ∈ guard.g.region, x ∉ zone)
    (hp : p ∉ b) (hq : q ∉ b) : BlackWins .black (stones b) (stones [p,q]) := by
  apply shadow.guard guard.g sep (fun _ h => h) (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => .inl h)
  · intro x hx
    right
    rcases List.mem_cons.mp hx with rfl | h
    · exact guard.first
    · exact List.mem_singleton.mp h ▸ guard.second
  · intro x hx hw
    rcases List.mem_cons.mp hw with rfl | h
    · exact hp hx
    · exact hq ((List.mem_singleton.mp h) ▸ hx)
  · intro r hr
    right
    obtain ⟨n1,n2⟩ := guard.clear r hr
    obtain ⟨m1,m2⟩ := guard.clear _ (guard.g.closed r hr)
    simp [stones,n1,n2,m1,m2]

/-- If either White stone is outside the central square, the horizontal Black
    pair has a winning continuation. The distant stone may be anywhere in ℤ². -/
theorem farPair {p q : Cell} (far : ¬Box 20 p) (hp : p ∉ horizontal) (hq : q ∉ horizontal)
    (diff : p ≠ q) : BlackWins .black (stones horizontal) (stones [p,q]) := by
  obtain ⟨r,hr,usableHere⟩ := findRow hq
  have check := List.all_eq_true.mp farVerified r hr
  simp only [verified,Bool.and_eq_true] at check
  obtain ⟨⟨subset,small⟩,replayed⟩ := check
  have smallZone : ∀ x ∈ r.zone, Box 11 x := fun x hx => of_decide_eq_true (List.all_eq_true.mp small x hx)
  have insideB : horizontal ⊆ r.zone := fun x hx => by simpa using List.all_eq_true.mp subset x hx
  have outside : p ∉ r.zone := by
    intro h; have inside := smallZone p h
    simp [Box] at *; omega
  simp only [usable,Bool.or_eq_true,Bool.and_eq_true,List.isEmpty_iff,Bool.not_eq_true',
    beq_iff_eq] at usableHere
  rcases usableHere with ⟨empty,clear⟩ | single
  · have replayed' := replayed
    rw [empty] at replayed'
    have shadow := replay_shadow (bans := []) (qs := []) replayed' Fits.nil (by simp [white]) insideB
    have noWhite : white [] [] = stones [] := by funext x; simp [white,stones]
    rw [noWhite] at shadow
    let g := twoGuard p q diff
    apply twoHidden shadow g _ hp hq
    intro x hx inZone
    rcases g.localToFirst x hx with rfl | close
    · simpa [inZone] using clear
    · have limit := smallZone x inZone
      simp [relative,Box] at close limit far
      omega
  · rw [single] at replayed
    have good := replay_sound (qs := [p]) replayed (.cons outside .nil) (by
      intro x hx
      simp only [white,List.mem_singleton]
      exact not_or.mpr ⟨fun e => hq (e ▸ hx), fun e => hp (e ▸ hx)⟩)
    have eq : white [q] [p] = stones [p,q] := by funext x; simp [white,stones,or_comm]
    exact eq ▸ good

end Gomoku
