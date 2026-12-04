import Gomoku.Batch
import Gomoku.Incremental

namespace Gomoku.Leaves.S011

private def text := include_str "../../data/leaves/S011.json"
private opaque book : Book := (readBook text).toOption.getD default
private opaque rows : List BaseRow := decodeRows text

private theorem same : pullBases rows = segment 11 := by decide +native

set_option maxHeartbeats 0 in
private theorem replayed : rows.all (Incremental.check book) = true := by decide +native

theorem won : AllWon (segment 11) := same ▸ Incremental.allSound replayed

end Gomoku.Leaves.S011
