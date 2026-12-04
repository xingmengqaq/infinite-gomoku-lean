import Gomoku.Bases
import Std.Data.DHashMap

namespace Gomoku.Fast

abbrev Key := List Cell × Nat

def gaps (k : Key) : List (List Cell) :=
  let ls := k.1.flatMap fun p => (windows p).map fun (a,d) =>
    (line a d).filter fun x => !k.1.contains x
  (ls.filter (fun l => l.length ≤ k.2)).eraseDups

private theorem mem_gaps {w : List Cell} {n p a d}
    (hp : p ∈ w) (hw : (a,d) ∈ windows p)
    (small : ((line a d).filter (fun x => !w.contains x)).length ≤ n) :
    ((line a d).filter fun x => !w.contains x) ∈ gaps (w,n) := by
  simp only [gaps,List.mem_eraseDups,List.mem_filter,decide_eq_true_eq]
  exact ⟨List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨(a,d),hw,rfl⟩⟩,small⟩

private theorem insufficient {holes : List Cell} {bans : List (List Cell)}
    (h : bans.length < holes.length) : canSupply holes bans = false := by
  cases bans with
  | nil => cases holes <;> simp_all [canSupply]
  | cons b bs => simp only [List.length_cons] at h; simp [canSupply,h]

private theorem line_ok {b w : List Cell} {bs : List (List Cell)} {a d p}
    (hp : p ∈ w) (hw : (a,d) ∈ windows p)
    (all : (gaps (w,bs.length)).all (fun hs => hs.any b.contains || !canSupply hs bs) = true) :
    safeLine b w bs (line a d) = true := by
  unfold safeLine
  let hs := (line a d).filter fun x => !w.contains x
  by_cases sz : hs.length ≤ bs.length
  · have h := List.all_eq_true.mp all hs (mem_gaps hp hw sz)
    simp only [Bool.or_eq_true,List.any_eq_true,Bool.not_eq_true'] at h ⊢
    rcases h with ⟨q,hq,hb⟩ | h
    · exact .inl ⟨q,(List.mem_filter.mp hq).1,hb⟩
    · exact .inr h
  · change ((line a d).any b.contains || !canSupply hs bs) = true
    rw [insufficient (Nat.lt_of_not_ge sz)]
    simp

def windowsAt (p : Cell) : List (List Cell) := (windows p).map fun (a,d) => line a d

structure Cache where
  geometry : Std.DHashMap Key (fun k => {ls : List (List Cell) // ls = gaps k}) := {}
  lines : Std.DHashMap Cell (fun p => {ls : List (List Cell) // ls = windowsAt p}) := {}

private def loadGaps (k : Key) : StateM Cache {ls : List (List Cell) // ls = gaps k} := do
  let c ← get
  if let some ls := c.geometry.get? k then return ls
  let ls := ⟨gaps k,rfl⟩
  let previous := if c.geometry.size ≥ 8192 then ∅ else c.geometry
  set {c with geometry := previous.insert k ls}
  return ls

private def loadLines (p : Cell) : StateM Cache {ls : List (List Cell) // ls = windowsAt p} := do
  let c ← get
  if let some ls := c.lines.get? p then return ls
  let ls := ⟨windowsAt p,rfl⟩
  set {c with lines := c.lines.insert p ls}
  return ls

abbrev Evidence (P : Prop) := {result : Bool // result = true → P}
private def no {P : Prop} : Evidence P := ⟨false,by simp⟩
private def yes {P : Prop} (h : P) : Evidence P := ⟨true,fun _ => h⟩

private def safe (b w : List Cell) (bs : List (List Cell)) : StateM Cache (Evidence (safeWhite b w bs = true)) := do
  if small : w.length + bs.length < 5 then return yes (by simp [safeWhite,small])
  if few : bs.length < 5 then
    let ls ← loadGaps (w,bs.length)
    if h : ls.val.all (fun hs => hs.any b.contains || !canSupply hs bs) then
      return yes (by
        rw [ls.property] at h
        unfold safeWhite
        split
        · rfl
        · simp only [decide_eq_true few,Bool.true_and]
          exact List.all_eq_true.mpr fun p hp => List.all_eq_true.mpr fun ⟨a,d⟩ hw => line_ok hp hw h)
  return no

private def finish (p : Cell) (b : List Cell) : StateM Cache (Evidence (winsAt p b = true)) := do
  let ls ← loadLines p
  if h : ls.val.any (fun l => l.all b.contains) then
    return yes (by simpa [ls.property,windowsAt,winsAt,List.any_map,Function.comp_def] using h)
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

end Gomoku.Fast

