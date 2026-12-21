import Batch
namespace DK72.Packed
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem mass99 : mass 99 99 < base := by decide +kernel
theorem check100 : square 100 = true := by decide +kernel
