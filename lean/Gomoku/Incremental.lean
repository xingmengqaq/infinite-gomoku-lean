import Gomoku.Fast

namespace Gomoku.Incremental

def through (r : Cell) (w : List Cell) (k : Nat) : List (List Cell) :=
  ((Fast.windowsAt r).map (fun l => l.filter (fun x => !w.contains x))).filter (fun l => l.length ≤ k)

def gaps : List Cell → Nat → List (List Cell)
  | [],_ => []
  | r :: ws,k => (through r (r::ws) k).eraseDups ++ gaps ws k

private theorem outside_filter {a d r : Cell} {ws : List Cell} (h : r ∉ line a d) :
    ((line a d).filter fun x => !(r :: ws).contains x) =
    ((line a d).filter fun x => !ws.contains x) := by
  apply List.filter_congr
  intro x hx
  have ne : x ≠ r := fun e => h (e ▸ hx)
  simp [ne]

private theorem contained {a d p : Cell} {k : Nat} {w : List Cell}
    (hp : p ∈ w) (hit : p ∈ line a d) (dir : d ∈ directions)
    (sz : ((line a d).filter fun x => !w.contains x).length ≤ k) :
    ((line a d).filter fun x => !w.contains x) ∈ gaps w k := by
  induction w with
  | nil => contradiction
  | cons r ws ih =>
    simp only [gaps,List.mem_append,List.mem_eraseDups]
    by_cases h : r ∈ line a d
    · left
      apply List.mem_filter.mpr
      refine ⟨List.mem_map.mpr ⟨line a d,?_,rfl⟩,by simpa using sz⟩
      exact List.mem_map.mpr ⟨(a,d),window_of_mem dir h,rfl⟩
    · right
      rw [outside_filter h] at sz ⊢
      apply ih _ sz
      rcases List.mem_cons.mp hp with rfl | old
      · exact False.elim (h hit)
      · exact old

private theorem noSupply {v : List Cell} {cs : List (List Cell)} (h : cs.length < v.length) :
    canSupply v cs = false := by
  cases cs with
  | nil => cases v <;> simp_all [canSupply]
  | cons b bs => simp only [List.length_cons] at h; simp [canSupply,h]

private theorem safe_sufficient {b w : List Cell} {bs : List (List Cell)}
    (few : bs.length < 5)
    (ok : (gaps w bs.length).all (fun hs => hs.any b.contains || !canSupply hs bs) = true) :
    safeWhite b w bs = true := by
  unfold safeWhite
  split
  · rfl
  · simp only [decide_eq_true few,Bool.true_and]
    refine List.all_eq_true.mpr fun p hp => List.all_eq_true.mpr fun ⟨a,d⟩ hw => ?_
    let hs := (line a d).filter fun x => !w.contains x
    change ((line a d).any b.contains || !canSupply hs bs) = true
    by_cases small : hs.length ≤ bs.length
    · have dir := direction_of_window hw
      have hit : p ∈ line a d := by
        obtain ⟨ed,_,rest⟩ := List.mem_flatMap.mp hw
        obtain ⟨i,hi,eq⟩ := List.mem_map.mp rest
        cases eq
        apply List.mem_map.mpr
        refine ⟨i,hi,?_⟩
        rcases p with ⟨x,y⟩
        simp [offset,Int.neg_mul] <;> omega
      have h := List.all_eq_true.mp ok hs (contained hp hit dir small)
      simp only [Bool.or_eq_true,List.any_eq_true,Bool.not_eq_true'] at h ⊢
      rcases h with ⟨q,inside,hb⟩ | safe
      · exact .inl ⟨q,(List.mem_filter.mp inside).1,hb⟩
      · exact .inr safe
    · have short : canSupply hs bs = false := noSupply (Nat.lt_of_not_ge small)
      simp [short]

structure Cache where
  geometry : Std.DHashMap Fast.Key (fun k => {ls : List (List Cell) // ls = gaps k.1 k.2}) := {}
  lines : Std.DHashMap Cell (fun p => {ls : List (List Cell) // ls = Fast.windowsAt p}) := {}

private def loadLines (p : Cell) : StateM Cache {ls : List (List Cell) // ls = Fast.windowsAt p} := do
  let c ← get
  if let some ls := c.lines.get? p then return ls
  let ls := ⟨Fast.windowsAt p,rfl⟩
  set {c with lines := c.lines.insert p ls}
  return ls

private def loadGaps (w : List Cell) (k : Nat) : StateM Cache {ls : List (List Cell) // ls = gaps w k} := do
  if let some ls := (← get).geometry.get? (w,k) then return ls
  match hw : w with
  | [] => return ⟨[],by simp [hw,gaps]⟩
  | p::ws =>
    let prev ← loadGaps ws k
    let lines ← loadLines p
    let added := (lines.val.map (fun l => l.filter (fun x => !(p::ws).contains x))).filter (fun l => l.length ≤ k)
    let v : {ls : List (List Cell) // ls = gaps (p::ws) k} := ⟨added.eraseDups ++ prev.val,by
      simp only [added,lines.property,prev.property,gaps,through]⟩
    modify fun c =>
      let old := if c.geometry.size ≥ 32768 then ∅ else c.geometry
      {c with geometry := old.insert (p::ws,k) v}
    return ⟨v.val,by simpa only [hw] using v.property⟩

open Fast (Evidence)
private def no {P : Prop} : Evidence P := ⟨false,by simp⟩
private def yes {P : Prop} (h : P) : Evidence P := ⟨true,fun _ => h⟩

private def safe (b w : List Cell) (bs : List (List Cell)) : StateM Cache (Evidence (safeWhite b w bs = true)) := do
  if small : w.length + bs.length < 5 then return yes (by simp [safeWhite,small])
  if few : bs.length < 5 then
    let ls ← loadGaps w bs.length
    if h : ls.val.all (fun hs => hs.any b.contains || !canSupply hs bs) then
      return yes (safe_sufficient few (by simpa only [ls.property] using h))
  return no


private def finish (p : Cell) (b : List Cell) : StateM Cache (Evidence (winsAt p b = true)) := do
  let ls ← loadLines p
  if h : ls.val.any (fun l => l.all b.contains) then
    return yes (by simpa [ls.property,Fast.windowsAt,winsAt,List.any_map,Function.comp_def] using h)
  return no

private def each {α : Type} {test : α → Bool}
    (getOne : (x : α) → StateM Cache (Evidence (test x = true))) :
    (xs : List α) → StateM Cache (Evidence (xs.all test = true))
  | [] => pure (yes rfl)
  | x :: xs => do
    let cur ← getOne x
    if h : cur.val then
      let rest ← each getOne xs
      if t : rest.val then return yes (by simp [List.all_cons,cur.property h,rest.property t])
    return no

def run (arena : Array Node) :
    (fuel ref : Nat) → (t : Turn) → (b w : List Cell) → (bs : List (List Cell)) →
      StateM Cache (Evidence (replay arena fuel ref t b w bs [] = true))
  | 0, _, _, _, _, _ => pure no
  | n+1, ref, turn, b,w,bs => do
    match h : arena[ref]?, ht : turn with
    | some (.attack p child), .black =>
      if free : noStone b w bs p then
        if hc : child.isSome then
          let j := child.get hc
          let result ← run arena n j .white (p::b) w bs
          if ok : result.val then return yes (by
            have hchild := result.property ok
            cases child with
            | none => simp at hc
            | some k => have hh : replay arena n k .white (p::b) w bs [] = true := hchild
                        simp only [replay,h,ht,free,hh,Bool.or_true,Bool.true_and])
        let won ← finish p (p::b)
        if ok : won.val then return yes (by simp only [replay,h,ht,free,won.property ok,Bool.true_or,Bool.true_and])
      return no
    | some (.defend other named), .white =>
      let secured ← safe b w ([] :: bs)
      if ok : secured.val then
        let outside ← run arena n other .black b w (named.map Prod.fst :: bs)
        if out : outside.val then
          let namedOK ← each (test := fun (r : Cell × Nat) => b.contains r.1 || w.contains r.1 ||
              replay arena n r.2 .black b (r.1::w) bs []) (fun r => do
            if hb : b.contains r.1 then return yes (by simp only [hb,Bool.true_or])
            if hw : w.contains r.1 then return yes (by simp only [hw,Bool.or_true,Bool.true_or])
            let result ← run arena n r.2 .black b (r.1::w) bs
            if hr : result.val then return yes (by simp [result.property hr])
            return no) named
          if allOk : namedOK.val then return yes (by
            simpa only [replay,h,ht,secured.property ok,List.append_nil,outside.property out,Bool.true_and,
              List.contains_nil,Bool.or_false] using namedOK.property allOk)
      return no
    | _,_ => return no

def check (book : Book) (r : BaseRow) : Bool :=
  r.b.all (fun p => !r.w.contains p) &&
  (((run book.nodes r.fuel r.root r.toBase.turn r.b r.w []).run' {}).val)

theorem sound {book : Book} {r : BaseRow} (ok : check book r = true) : r.toBase.Won := by
  apply BaseRow.sound (book := book)
  simp only [check,Bool.and_eq_true] at ok
  simp only [BaseRow.check,Bool.and_eq_true]
  exact ⟨ok.1,((run book.nodes r.fuel r.root r.toBase.turn r.b r.w []).run' {}).property ok.2⟩

theorem allSound {book : Book} {rs : List BaseRow} (ok : rs.all (check book) = true) :
    ∀ s ∈ pullBases rs, Base.Won s := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  exact sound (List.all_eq_true.mp ok r hr)

end Gomoku.Incremental

