import Gomoku.Incremental

namespace Gomoku.Shared

abbrev Good (t : Turn) (b w : List Cell) (bans : List (List Cell)) :=
  ∀ qs, Fits bans qs → (∀ p ∈ b, ¬white w qs p) → BlackWins t (stones b) (white w qs)

deriving instance Hashable for Turn

structure Key where
  turn : Turn
  b : List Cell
  w : List Cell
  bans : List (List Cell)
  deriving DecidableEq, Hashable

def Key.Good (k : Key) := Shared.Good k.turn k.b k.w k.bans

def ordered (xs : List Cell) := xs.mergeSort (fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))
def trim (b w xs : List Cell) := ordered (xs.filter (fun p => !b.contains p && !w.contains p))
def key (t : Turn) (b w : List Cell) (bans : List (List Cell)) : Key :=
  ⟨t,ordered b,ordered w,bans.map (trim b w)⟩

private theorem relaxed {b w bans qs} (fit : Fits bans qs) : Fits (bans.map (trim b w)) qs := by
  induction fit with
  | nil => exact .nil
  | cons h _ ih =>
    apply Fits.cons _ ih
    intro mem
    exact h (List.mem_filter.mp (List.mem_mergeSort.mp mem)).1

private theorem raw {t b w bans} (valid : (key t b w bans).Good) : Good t b w bans := by
  intro qs fit disj
  have hb : stones (ordered b) = stones b := by funext x; simp [stones,ordered]
  have hw : white (ordered w) qs = white w qs := by funext x; simp [white,ordered]
  have solved := valid qs (relaxed fit) (fun p hp => by
    rw [show (key t b w bans).w = ordered w from rfl,hw]
    exact disj p (List.mem_mergeSort.mp hp))
  change BlackWins t (stones (ordered b)) (white (ordered w) qs) at solved
  rwa [hb,hw] at solved

private theorem attack {p b w bans} (free : noStone b w bans p = true)
    (cont : winsAt p (p::b) = true ∨ Good .white (p::b) w bans) : Good .black b w bans := by
  intro qs fit disj
  simp only [noStone,Bool.and_eq_true,Bool.not_eq_true'] at free
  obtain ⟨⟨black,named⟩,unknown⟩ := free
  have hb : p ∉ b := by simpa using black
  have hw : ¬white w qs p := by
    rintro (hit | hit)
    · exact (by simpa using named : p ∉ w) hit
    · exact fit.misses (fun ban h => by simpa using List.all_eq_true.mp unknown ban h) hit
  rcases cont with win | next
  · exact .win p hb hw (stones_cons p b ▸ winsAt_sound win)
  · have after := next qs fit (fun x hx => (List.mem_cons.mp hx).elim (fun eq => eq ▸ hw) (disj x))
    exact .play p hb hw (stones_cons p b ▸ after)

private theorem defend {b w bans} {cases : List (Cell × Nat)}
    (safe : safeWhite b w ([] :: bans) = true)
    (other : Good .black b w (cases.map Prod.fst :: bans))
    (named : ∀ r ∈ cases, r.1 ∈ b ∨ r.1 ∈ w ∨ Good .black b (r.1::w) bans) :
    Good .white b w bans := by
  intro qs fit disj
  have legal (p) (hb : p ∉ b) : ∀ x ∈ b, ¬add p (white w qs) x := by
    intro x hx hit
    rcases hit with rfl | old
    · exact hb hx
    · exact disj x hx old
  apply BlackWins.reply
  · intro p hb _
    rw [← white_unnamed]
    exact safeWhite_sound (.cons (by simp) fit) (white_unnamed p w qs ▸ legal p hb) safe
  · intro p hb hw
    by_cases mem : p ∈ cases.map Prod.fst
    · obtain ⟨⟨v,j⟩,present,eq⟩ := List.mem_map.mp mem
      change v = p at eq; subst v
      have next := ((named (p,j) present).resolve_left hb).resolve_left (fun hp => hw (.inl hp))
      rw [← white_fixed]
      exact next qs fit (white_fixed p w qs ▸ legal p hb)
    · rw [← white_unnamed]
      exact other (p::qs) (.cons mem fit) (white_unnamed p w qs ▸ legal p hb)

abbrev Ev := Fast.Evidence
private def no {P : Prop} : Ev P := ⟨false,by simp⟩
private def yes {P : Prop} (h : P) : Ev P := ⟨true,fun _ => h⟩

private theorem tooFew {v : List Cell} {bs : List (List Cell)} (h : bs.length < v.length) :
    canSupply v bs = false := by
  cases bs with
  | nil => cases v <;> simp_all [canSupply]
  | cons b bs => simp only [List.length_cons] at h; simp [canSupply,h]

private theorem gapsSafe {b w : List Cell} {bs : List (List Cell)} (few : bs.length < 5)
    (ok : (Fast.gaps (w,bs.length)).all (fun hs => hs.any b.contains || !canSupply hs bs) = true) :
    safeWhite b w bs = true := by
  unfold safeWhite
  split
  · rfl
  · simp only [decide_eq_true few,Bool.true_and]
    refine List.all_eq_true.mpr fun p hp => List.all_eq_true.mpr fun ⟨a,d⟩ hw => ?_
    let hs := (line a d).filter fun x => !w.contains x
    change ((line a d).any b.contains || !canSupply hs bs) = true
    by_cases small : hs.length ≤ bs.length
    · have member : hs ∈ Fast.gaps (w,bs.length) := by
        simp only [Fast.gaps,List.mem_eraseDups,List.mem_filter,decide_eq_true_eq]
        exact ⟨List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨(a,d),hw,rfl⟩⟩,small⟩
      have passed := List.all_eq_true.mp ok hs member
      simp only [Bool.or_eq_true,List.any_eq_true,Bool.not_eq_true'] at passed ⊢
      rcases passed with ⟨q,inside,hb⟩ | safe
      · exact .inl ⟨q,(List.mem_filter.mp inside).1,hb⟩
      · exact .inr safe
    · rw [tooFew (Nat.lt_of_not_ge small)]; simp

structure Cache where
  solved : Std.DHashMap Key (fun k => PLift k.Good) := {}
  geometry : Std.DHashMap Fast.Key (fun k => {ls : List (List Cell) // ls = Fast.gaps k}) := {}

private def holes (k : Fast.Key) : StateM Cache {ls : List (List Cell) // ls = Fast.gaps k} := do
  if let some ls := (← get).geometry.get? k then return ls
  let ls := ⟨Fast.gaps k,rfl⟩
  modify fun c =>
    let previous := if c.geometry.size ≥ 32768 then ∅ else c.geometry
    {c with geometry := previous.insert k ls}
  return ls

private def secure (b w : List Cell) (bs : List (List Cell)) : StateM Cache (Ev (safeWhite b w bs = true)) := do
  if small : w.length + bs.length < 5 then return yes (by simp [safeWhite,small])
  if few : bs.length < 5 then
    let ls ← holes (w,bs.length)
    if passed : ls.val.all (fun hs => hs.any b.contains || !canSupply hs bs) then
      return yes (gapsSafe few (by simpa only [ls.property] using passed))
  return no

private def allCases {α} {P : α → Prop} (f : (x : α) → StateM Cache (Ev (P x))) :
    (xs : List α) → StateM Cache (Ev (∀ x ∈ xs, P x))
  | [] => pure (yes (by simp))
  | x::xs => do
    let a ← f x
    if ha : a.val then
      let tail ← allCases f xs
      if ht : tail.val then return yes (by
        intro y hy
        exact (List.mem_cons.mp hy).elim (fun e => e ▸ a.property ha) (tail.property ht y))
    return no

private abbrev Next := (ref : Nat) → (t : Turn) → (b w : List Cell) → (bs : List (List Cell)) →
  StateM Cache (Ev (Good t b w bs))

private def node (arena : Array Node) (ref : Nat) (k : Key) (next : Next) :
    StateM Cache (Ev k.Good) := do
  match arena[ref]?, ht : k.turn with
  | some (.attack p child), .black =>
    if free : noStone k.b k.w k.bans p then
      if let some j := child then
        let result ← next j .white (p::k.b) k.w k.bans
        if ok : result.val then return yes (by simpa only [Key.Good,ht] using attack free (.inr (result.property ok)))
      if win : winsAt p (p::k.b) then return yes (by simpa only [Key.Good,ht] using attack free (.inl win))
    return no
  | some (.defend other cases), .white =>
    let checked ← secure k.b k.w ([]::k.bans)
    if hs : checked.val then
      let outside ← next other .black k.b k.w (cases.map Prod.fst :: k.bans)
      if h : outside.val then
        let named ← allCases (P := fun (r : Cell × Nat) => r.1 ∈ k.b ∨ r.1 ∈ k.w ∨
          Good .black k.b (r.1::k.w) k.bans) (fun r => do
          if hb : r.1 ∈ k.b then return yes (.inl hb)
          if hw : r.1 ∈ k.w then return yes (.inr (.inl hw))
          let result ← next r.2 .black k.b (r.1::k.w) k.bans
          if ok : result.val then return yes (.inr (.inr (result.property ok)))
          return no) cases
        if full : named.val then return yes (by
          simpa only [Key.Good,ht] using (defend (checked.property hs) (outside.property h) (named.property full)))
    return no
  | _,_ => return no

private def run (arena : Array Node) : Nat → Next
  | 0 => fun _ _ _ _ _ => pure no
  | fuel+1 => fun ref t b w bs => do
    let k := key t b w bs
    if let some stored := (← get).solved.get? k then return yes (raw stored.down)
    let result ← node arena ref k (run arena fuel)
    if ok : result.val then
      let win := result.property ok
      modify fun cache =>
        let prev := if cache.solved.size ≥ 98304 then ∅ else cache.solved
        {cache with solved := prev.insert k ⟨win⟩}
      return yes (raw win)
    return no

def check (book : Book) (r : BaseRow) : Bool :=
  r.b.all (fun p => !r.w.contains p) &&
  ((run book.nodes r.fuel r.root r.toBase.turn r.b r.w []).run' {}).val

theorem sound {book : Book} {r : BaseRow} (h : check book r = true) : r.toBase.Won := by
  simp only [check,Bool.and_eq_true] at h
  have pr := ((run book.nodes r.fuel r.root r.toBase.turn r.b r.w []).run' {}).property h.2
  have legal : ∀ p ∈ r.b, ¬white r.w [] p := fun p hp => by simpa [white] using List.all_eq_true.mp h.1 p hp
  have win := pr [] .nil legal
  have same : white r.w [] = stones r.w := by funext x; simp [white,stones]
  rw [same] at win
  exact win

theorem allSound {rs : List BaseRow} {book : Book} (h : rs.all (check book) = true) :
    ∀ s ∈ pullBases rs, Base.Won s := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  exact sound (List.all_eq_true.mp h r hr)

end Gomoku.Shared

