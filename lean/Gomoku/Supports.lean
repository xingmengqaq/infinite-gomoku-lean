import Gomoku.Support

namespace Gomoku
open Lean

private def file := include_str "../data/supports.json"
private opaque supportBook : Book := (readBook file).toOption.getD default

opaque supports : List Support := ((Json.parse file).bind
  (fun j => j.getObjValAs? (List Support) "rows")).toOption.getD []

set_option maxHeartbeats 0 in
theorem supports_verified : supports.all (Support.check supportBook) = true := by decide +native

theorem support_ok {s : Support} (h : s ∈ supports) : ∃ b : Book, s.check b = true :=
  ⟨supportBook,List.all_eq_true.mp supports_verified s h⟩

end Gomoku

