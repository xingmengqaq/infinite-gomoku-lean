import Gomoku.Batch
import Gomoku.Incremental

namespace Gomoku.Leaves.S000

private def text := include_str "../../data/leaves/S000.json"
private opaque book : Book := (readBook text).toOption.getD default
private opaque rows : List BaseRow := decodeRows text

private theorem same : pullBases rows = segment 0 := by decide +native

set_option maxHeartbeats 0 in
private theorem replayed : rows.all (Incremental.check book) = true := by decide +native

theorem won : AllWon (segment 0) := same ▸ Incremental.allSound replayed

end Gomoku.Leaves.S000
