import Gomoku.Book
import Gomoku.Symmetry

namespace Gomoku

theorem Book.cover {book : Book} {fuel b w ex} (ok : book.check fuel .white b w ex = true)
    (disjoint : ∀ p ∈ b, p ∉ w) : Solved .white ex (stones b) (stones w) := by
  have h := replay_sound ok Fits.nil (qs := []) (by simpa [white] using disjoint)
  have e : white w [] = stones w := by funext x; simp [white, stones]
  rwa [e] at h

theorem sameStones {a b : List Cell} (h : (a.all b.contains && b.all a.contains) = true) :
    stones a = stones b := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact funext fun x => propext ⟨h.1 x,h.2 x⟩

theorem reorder {b w b' w' : List Cell} {t} (h : BlackWins t (stones b) (stones w))
    (hb : (b.all b'.contains && b'.all b.contains) = true)
    (hw : (w.all w'.contains && w'.all w.contains) = true) :
    BlackWins t (stones b') (stones w') := sameStones hb ▸ sameStones hw ▸ h

theorem shortBoard {w : List Cell} (small : w.length < 5) : ¬ Five (stones w) := by
  rintro ⟨a,d,hd,hall⟩
  have le := (line_nodup a d hd).length_le_of_subset (l₂ := w) (fun _ hx => hall _ hx)
  simp at le
  omega

end Gomoku
