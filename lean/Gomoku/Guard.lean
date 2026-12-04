import Gomoku.Shadow

namespace Gomoku

/-- Every five meeting two cells of the region includes a matched pair.
    Black answers the first White move in an untouched pair at its mate. -/
structure Guard where
  region : List Cell
  paired : List Cell
  mate : Cell → Cell
  within : paired ⊆ region
  closed : ∀ p ∈ paired, mate p ∈ paired
  invol : ∀ p ∈ paired, mate (mate p) = p
  distinct : ∀ p ∈ paired, p ≠ mate p
  hits : ∀ a d, d ∈ directions → ∀ p ∈ line a d, p ∈ region →
    ∀ q ∈ line a d, q ∈ region → p ≠ q →
    ∃ r ∈ paired, r ∈ line a d ∧ mate r ∈ line a d

def BoardSub (s t : Stones) := ∀ x, s x → t x

theorem Five.enlarge {s t : Stones} (h : Five s) (le : BoardSub s t) : Five t := by
  obtain ⟨a,d,hd,hl⟩ := h
  exact ⟨a,d,hd,fun p hp => le p (hl p hp)⟩

private def east : List Cell → Int
  | [] => 0
  | p :: ps => max (p.1 + 1) (east ps)
private theorem belowEast {p : Cell} {s : List Cell} (h : p ∈ s) : p.1 < east s := by
  induction s with
  | nil => contradiction
  | cons q ps ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [east]; omega
    · have := ih h; simp [east]; omega
private theorem outsidePoint (s : List Cell) : (east s,0) ∉ s := fun h =>
  (Int.lt_irrefl _) (belowEast h)

private structure Covered (g : Guard) (b w B W : Stones) : Prop where
  black : BoardSub b B
  white : BoardSub w W
  extraB : ∀ x, B x → b x ∨ x ∈ g.region
  extraW : ∀ x, W x → w x ∨ x ∈ g.region
  legal : ∀ x, B x → ¬ W x
  pairs : ∀ r ∈ g.paired, (B r ∨ B (g.mate r)) ∨ (¬W r ∧ ¬W (g.mate r))

private theorem forbidPair {g : Guard} {b w B W} (I : Covered g b w B W)
    {q} (hb : ¬B q) {r} (hr : r ∈ g.paired) :
    ¬(add q W r ∧ add q W (g.mate r)) := by
  intro ⟨u,v⟩
  have free {x} (h : add q W x) : ¬B x := fun bx =>
    h.elim (fun e => hb (e ▸ bx)) (I.legal x bx)
  rcases I.pairs r hr with (h | h) | ⟨nr,nm⟩
  · exact free u h
  · exact free v h
  · exact g.distinct r hr ((u.resolve_right nr).trans (v.resolve_right nm).symm)

private theorem protectWhite {g : Guard} {zone : List Cell} {b w B W} (I : Covered g b w B W)
    (separate : ∀ r ∈ g.region, r ∉ zone)
    (safe : ∀ p, ¬b p → ¬w p → ∀ s, s ∉ zone → ¬Five (add s (add p w)))
    {q} (hb : ¬ B q) (hw : ¬ W q) : ¬ Five (add q W) := by
  rintro ⟨a,d,hd,allW⟩
  have virtualSafe := safe q (fun x => hb (I.black _ x)) (fun x => hw (I.white _ x))
  have missing {v} (hl : v ∈ line a d) (hn : ¬add q w v) : v ∈ g.region := by
    rcases allW v hl with eq | old
    · exact False.elim (hn (.inl eq))
    · exact (I.extraW v old).resolve_left (fun x => hn (.inr x))
  by_cases gaps : ∃ r ∈ line a d, ¬add q w r
  · obtain ⟨r,hl,hr⟩ := gaps
    apply virtualSafe r (separate _ (missing hl hr))
    refine ⟨a,d,hd,?_⟩
    intro v hv
    by_cases nominal : add q w v
    · exact .inr nominal
    · left
      apply Classical.byContradiction
      intro ne
      obtain ⟨u,hu,lu,lm⟩ := g.hits a d hd v hv (missing hv nominal) r hl (missing hl hr) ne
      exact forbidPair I hb hu ⟨allW u lu, allW _ lm⟩
  · exact virtualSafe _ (outsidePoint zone) ⟨a,d,hd,fun x hx =>
      .inr (Classical.byContradiction (fun miss => gaps ⟨x,hx,miss⟩))⟩

private noncomputable def remaining (ps : List Cell) (B : Stones) : Nat := by
  classical exact (ps.filter fun p => !decide (B p)).length

private theorem remaining_add (ps : List Cell) (B : Stones) (q : Cell) (mem : q ∈ ps)
    (hb : ¬B q) : remaining ps (add q B) < remaining ps B := by
  classical
  have drop := (List.length_filter_lt_length_iff_exists
    (p := fun x : Cell => decide (x ≠ q)) (l := ps.filter fun p => !decide (B p))).mpr
    ⟨q, by simp [mem, hb], by simp⟩
  have combine (x : Cell) :
      (!decide (x = q) && !decide (B x)) = !decide (add q B x) := by
    by_cases e : x = q <;> by_cases v : B x <;> simp [add,e,v]
  simpa only [remaining, List.filter_filter, decide_not, combine] using drop

theorem ShadowWin.guard {zone t b w} (h : ShadowWin zone t b w)
    (g : Guard) (separate : ∀ p ∈ g.region, p ∉ zone)
    {B W : Stones} (black : BoardSub b B) (whiteSub : BoardSub w W)
    (extraB : ∀ x, B x → b x ∨ x ∈ g.region)
    (extraW : ∀ x, W x → w x ∨ x ∈ g.region)
    (legal : ∀ p, B p → ¬W p)
    (pairs : ∀ r ∈ g.paired, (B r ∨ B (g.mate r)) ∨ (¬W r ∧ ¬W (g.mate r))) :
    BlackWins t B W := by
  classical
  have initial : Covered g b w B W := ⟨black,whiteSub,extraB,extraW,legal,pairs⟩
  clear black whiteSub extraB extraW legal pairs
  induction h generalizing B W with
  | win p inside hb hw hfive =>
    apply BlackWins.win p
    · exact fun hp => (initial.extraB _ hp).elim hb (fun hr => separate p hr inside)
    · exact fun hp => (initial.extraW _ hp).elim hw (fun hr => separate p hr inside)
    · exact hfive.enlarge (fun x h => h.imp_right (initial.black x))
  | @play b w p inside hb hw _ ih =>
    have nb : ¬B p := fun hp => (initial.extraB _ hp).elim hb (fun hr => separate p hr inside)
    have nw : ¬W p := fun hp => (initial.extraW _ hp).elim hw (fun hr => separate p hr inside)
    apply BlackWins.play p nb nw
    apply ih
    refine ⟨fun x h => h.imp_right (initial.black x), initial.white, ?_, initial.extraW, ?_, ?_⟩
    · intro x h
      exact h.elim (fun e => .inl (.inl e)) (fun old => (initial.extraB x old).imp_left Or.inr)
    · intro x h
      exact h.elim (fun e => e ▸ nw) (initial.legal x)
    · intro r hr
      exact (initial.pairs r hr).imp_left (fun held => held.imp Or.inr Or.inr)
  | @reply b w safe _ ih =>
    suffices aux : ∀ n B W, remaining g.paired B = n → Covered g b w B W → BlackWins .white B W by
      exact aux _ _ _ rfl initial
    intro n
    induction n using Nat.strongRecOn with
    | ind n smaller =>
      intro B W size I
      apply BlackWins.reply (fun _ => protectWhite I separate safe)
      intro q nb nw
      have nominalB : ¬b q := fun x => nb (I.black _ x)
      have nominalW : ¬w q := fun x => nw (I.white _ x)
      by_cases detour : q ∈ g.paired ∧ ¬ B (g.mate q)
      · obtain ⟨hq, nm⟩ := detour
        have fresh := (I.pairs q hq).resolve_left (not_or.mpr ⟨nb,nm⟩)
        have mateRegion := g.within (g.closed q hq)
        have qRegion := g.within hq
        have mateFree : ¬ add q W (g.mate q) := not_or.mpr ⟨(g.distinct q hq).symm, fresh.2⟩
        apply BlackWins.play (g.mate q) nm mateFree
        have lt := remaining_add g.paired B (g.mate q) (g.closed q hq) nm
        rw [size] at lt
        apply smaller _ lt _ _ rfl
        refine ⟨fun x bx => .inr (I.black x bx), fun x wx => .inr (I.white x wx),
          fun x bx => bx.elim (fun e => .inr (e ▸ mateRegion)) (I.extraB x),
          fun x wx => wx.elim (fun e => .inr (e ▸ qRegion)) (I.extraW x), ?_, ?_⟩
        · intro x bx wx
          rcases bx with rfl | old
          · exact mateFree wx
          · exact wx.elim (fun e => nb (e ▸ old)) (I.legal x old)
        · intro r hr
          by_cases eq : r = q
          · exact .inl (.inr (.inl (congrArg g.mate eq)))
          by_cases eq' : g.mate r = q
          · exact .inl (.inl (.inl ((g.invol r hr).symm.trans (congrArg g.mate eq'))))
          exact (I.pairs r hr).imp (fun x => x.imp Or.inr Or.inr)
            (fun x => ⟨not_or.mpr ⟨eq,x.1⟩,not_or.mpr ⟨eq',x.2⟩⟩)
      · apply ih q nominalB nominalW
        refine ⟨I.black, fun x wx => wx.imp_right (I.white x), I.extraB, ?_, ?_, ?_⟩
        · intro x wx
          exact wx.elim (fun e => .inl (.inl e)) (fun old => (I.extraW x old).imp_left Or.inr)
        · intro x bx wx
          exact wx.elim (fun e => nb (e ▸ bx)) (I.legal x bx)
        · intro r hr
          by_cases eq : r = q
          · subst r
            exact .inl (.inr (Classical.byContradiction (fun nm => detour ⟨hr,nm⟩)))
          by_cases eq' : g.mate r = q
          · have hq : q ∈ g.paired := eq' ▸ g.closed r hr
            have br : B (g.mate q) := Classical.byContradiction (fun nm => detour ⟨hq,nm⟩)
            exact .inl (.inl (by simpa [← eq', g.invol r hr] using br))
          exact (I.pairs r hr).imp_right fun x =>
            ⟨not_or.mpr ⟨eq,x.1⟩,not_or.mpr ⟨eq',x.2⟩⟩

end Gomoku
