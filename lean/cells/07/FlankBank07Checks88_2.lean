module

public import FlankBank07Data88
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank07Replay88

theorem plusChunk34_ok_arith : packedRun cellData (1) plusChunk34 (1051735296,[1613827412770454, 1619490778724766, 1616523886227973, 1616794128473054, 111192177597159, 111218763426343]) = some (1073741824,[1420786165055423, 1426555863625541, 1423538570846510, 1423803284393655, 95284003491379, 95309543269834]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank07Replay88
