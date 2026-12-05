module

public import FlankBank07Data243
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank07Replay243

theorem plusChunk34_ok_arith : packedRun cellData (1) plusChunk34 (1029292288,[2320420647661070, 2325978506645921, 2323064549489235, 2323334478234911, 128357323034500, 128376511942482]) = some (1073741824,[1810961037807875, 1816730431251281, 1813716235105251, 1813975112259134, 95323230089487, 95340926239928]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank07Replay243
