import Gomoku.Guard

namespace Gomoku

def shift (p q : Cell) : Cell := (p.1 + q.1, p.2 + q.2)
def relative (p q : Cell) : Cell := (q.1 - p.1, q.2 - p.2)
@[simp] theorem unshift (p q : Cell) : relative p (shift p q) = q := by
  rcases q with ⟨x,y⟩; simp [shift,relative] <;> omega
@[simp] theorem reshift (p q : Cell) : shift p (relative p q) = q := by
  rcases q with ⟨x,y⟩; simp [shift,relative] <;> omega
@[simp] theorem shift_zero (p : Cell) : shift p (0,0) = p := by simp [shift]

theorem mem_shift {p x : Cell} {s : List Cell} :
    x ∈ s.map (shift p) ↔ relative p x ∈ s := by
  constructor
  · intro h
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp h
    simpa using hm
  · intro h; exact List.mem_map.mpr ⟨_,h,reshift ..⟩

private theorem translated_line (p a d : Cell) :
    line (shift p a) d = (line a d).map (shift p) := by
  simp only [line,List.map_map]
  apply List.map_congr_left
  intro i _
  simp [Function.comp,shift,offset,Int.add_assoc]

def Guard.translate (g : Guard) (p : Cell) : Guard where
  region := g.region.map (shift p)
  paired := g.paired.map (shift p)
  mate := fun q => shift p (g.mate (relative p q))
  within := fun _ h => mem_shift.mpr (g.within (mem_shift.mp h))
  closed := fun q h => List.mem_map.mpr ⟨_,g.closed _ (mem_shift.mp h),rfl⟩
  invol := by intro q h; simp [g.invol _ (mem_shift.mp h)]
  distinct := by
    intro q h e
    exact g.distinct _ (mem_shift.mp h) (by simpa using congrArg (relative p) e)
  hits := by
    intro a d hd x hx xr y hy yr ne
    have eq : line a d = (line (relative p a) d).map (shift p) := by
      rw [← translated_line,reshift]
    rw [eq] at hx hy ⊢
    have diff : relative p x ≠ relative p y := fun e => ne (by simpa using congrArg (shift p) e)
    obtain ⟨r,hr,h1,h2⟩ := g.hits _ _ hd _ (mem_shift.mp hx) (mem_shift.mp xr)
      _ (mem_shift.mp hy) (mem_shift.mp yr) diff
    exact ⟨shift p r,List.mem_map.mpr ⟨r,hr,rfl⟩,List.mem_map.mpr ⟨r,h1,rfl⟩,
      by simpa using (List.mem_map.mpr ⟨g.mate r,h2,rfl⟩ :
        shift p (g.mate r) ∈ (line (relative p a) d).map (shift p))⟩

structure MatchPlan where
  seeds : List Cell
  edges : List (Cell × Cell)
  deriving Inhabited

def MatchPlan.directed (s : MatchPlan) := s.edges ++ s.edges.map Prod.swap
def MatchPlan.paired (s : MatchPlan) := s.directed.map Prod.fst
def MatchPlan.region (s : MatchPlan) := s.seeds ++ s.paired
def MatchPlan.mate (s : MatchPlan) (q : Cell) :=
  ((s.directed.find? (fun e => e.1 == q)).map Prod.snd).getD q

def MatchPlan.valid (s : MatchPlan) : Bool :=
  s.paired.all (fun p => s.paired.contains (s.mate p) &&
    s.mate (s.mate p) == p && p != s.mate p) &&
  s.region.all fun p => (windows p).all fun (a,d) =>
    let l := line a d
    l.all fun q => !s.region.contains q || p == q ||
      s.paired.any fun r => l.contains r && l.contains (s.mate r)

def MatchPlan.guard (s : MatchPlan) (ok : s.valid = true) : Guard where
  region := s.region
  paired := s.paired
  mate := s.mate
  within := fun _ hp => List.mem_append_right _ hp
  closed := by
    intro p hp
    simp only [valid,Bool.and_eq_true] at ok
    have h := List.all_eq_true.mp ok.1 p hp
    simp only [Bool.and_eq_true,List.contains_iff_mem] at h
    exact h.1.1
  invol := by
    intro p hp
    simp only [valid,Bool.and_eq_true] at ok
    have h := List.all_eq_true.mp ok.1 p hp
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact h.1.2
  distinct := by
    intro p hp
    simp only [valid,Bool.and_eq_true] at ok
    have h := List.all_eq_true.mp ok.1 p hp
    simp only [Bool.and_eq_true,bne_iff_ne] at h
    exact h.2
  hits := by
    intro a d hd p hp pr q hq qr diff
    simp only [valid,Bool.and_eq_true] at ok
    have k := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok.2 p pr)
      (a,d) (window_of_mem hd hp)) q hq
    simp [qr,diff] at k
    obtain ⟨x,y,hm,hl,ht⟩ := k
    exact ⟨(x,y),hm,hl,ht⟩

def neighbors : List Cell :=
  directions.flatMap fun d => steps.flatMap fun i => steps.map fun j => offset (0,0) d (j-i)

theorem relative_neighbor {a d p q} (hd : d ∈ directions) (hp : p ∈ line a d)
    (hq : q ∈ line a d) : relative p q ∈ neighbors := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  apply List.mem_flatMap.mpr
  refine ⟨d,hd,List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,?_⟩⟩⟩
  simp [offset,relative,Int.sub_mul] <;> omega

structure TwoGuard (p q : Cell) where
  g : Guard
  first : p ∈ g.region
  second : q ∈ g.region
  clear : ∀ x ∈ g.paired, x ≠ p ∧ x ≠ q
  localToFirst : ∀ x ∈ g.region, x = q ∨
    ((relative p x).1.natAbs ≤ 8 ∧ (relative p x).2.natAbs ≤ 8)

private def apart (p q : Cell) (h : relative p q ∉ neighbors) : TwoGuard p q where
  g := {
    region := [p,q], paired := [], mate := id
    within := by simp
    closed := by simp
    invol := by simp
    distinct := by simp
    hits := by
      intro a d hd u lu ur v lv vr ne
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ur vr
      rcases ur with rfl | rfl <;> rcases vr with h' | h' <;> subst h' <;>
        first | contradiction | exact False.elim (h (relative_neighbor hd lu lv)) |
          exact False.elim (h (relative_neighbor hd lv lu))
  }
  first := by simp
  second := by simp
  clear := by simp
  localToFirst := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [relative]

private def pairPlan (v : Cell) : MatchPlan :=
  let k := max v.1.natAbs v.2.natAbs
  let point := fun t : Int => (t * v.1.sign,t * v.2.sign)
  let edges : List (Int × Int) := match k with
    | 1 => [(-2,-1),(2,3)]
    | 2 => [(-3,-2),(-1,1),(3,4)]
    | 3 => [(-3,-2),(1,2),(4,5)]
    | _ => [(-2,-1),(1,2),(5,6)]
  ⟨[(0,0),v], edges.map (fun (a,b) => (point a,point b))⟩

private theorem plans_checked : (neighbors.all fun v =>
    v == (0,0) || ((pairPlan v).valid &&
      (pairPlan v).paired.all (fun p => p != (0,0) && p != v) &&
      (pairPlan v).region.all (fun p => decide (p.1.natAbs ≤ 8 ∧ p.2.natAbs ≤ 8)))) = true := by
  decide +native

def twoGuard (p q : Cell) (distinct : p ≠ q) : TwoGuard p q := by
  let v := relative p q
  by_cases near : v ∈ neighbors
  · have vz : v ≠ (0,0) := by
      intro e; apply distinct; have := congrArg (shift p) e
      simpa [v] using this.symm
    have ok := List.all_eq_true.mp plans_checked v near
    simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at ok
    obtain ⟨⟨valid,clear⟩,bound⟩ := ok.resolve_left vz
    let g := (pairPlan v).guard valid
    refine ⟨g.translate p,mem_shift.mpr ?_,mem_shift.mpr ?_,?_,?_⟩
    · change relative p p ∈ [(0,0),v] ++ _
      simp [relative]
    · exact List.mem_append_left _ (by simp [v] : relative p q ∈ [(0,0),v])
    · intro x hx
      have c := List.all_eq_true.mp clear (relative p x) (mem_shift.mp hx)
      simp only [Bool.and_eq_true,bne_iff_ne] at c
      exact ⟨fun e => c.1 (by simp [e,relative]),fun e => c.2 (e ▸ rfl)⟩
    · intro x hx
      right
      simpa using List.all_eq_true.mp bound (relative p x) (mem_shift.mp hx)
  · exact apart p q near

end Gomoku
