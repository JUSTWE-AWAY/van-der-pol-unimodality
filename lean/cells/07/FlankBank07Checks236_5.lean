module

public import FlankBank07Data236
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank07Replay236

theorem plusChunk35_ok_arith : packedRun cellData (1) plusChunk35 (1029302016,[2306258080906291, 2311816060041298, 2308901968074524, 2309172045224779, 128351410593126, 128370766201673]) = some (1073741824,[1800143811888314, 1805913273820457, 1802898970660211, 1803157992324125, 95324718516069, 95342568833413]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank07Replay236
