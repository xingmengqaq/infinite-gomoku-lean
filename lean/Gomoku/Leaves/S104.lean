import Gomoku.Batch
import Gomoku.Shared

namespace Gomoku.Leaves.S104

private def text := include_str "../../data/leaves/S104.json"
private opaque book : Book := (readBook text).toOption.getD default
private opaque rows : List BaseRow := decodeRows text

private theorem same : pullBases rows = segment 104 := by decide +native

set_option maxHeartbeats 0 in
private theorem replayed : rows.all (Shared.check book) = true := by decide +native

theorem won : AllWon (segment 104) := same ▸ Shared.allSound replayed

end Gomoku.Leaves.S104
