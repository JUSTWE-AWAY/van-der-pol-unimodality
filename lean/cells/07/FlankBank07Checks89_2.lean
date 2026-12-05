module

public import FlankBank07Data89
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank07Replay89

theorem plusChunk34_ok_arith : packedRun cellData (1) plusChunk34 (1029726208,[1811796156059765, 1817356543970232, 1814438321895393, 1814714198436340, 127980345072158, 128007950562933]) = some (1073741824,[1422578253229470, 1428347962588000, 1425330681504458, 1425595361206199, 95284875831932, 95310364460935]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank07Replay89
