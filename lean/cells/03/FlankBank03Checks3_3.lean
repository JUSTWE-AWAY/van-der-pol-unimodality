module

public import FlankBank03Data3

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank03Replay3

theorem plusChunk21_ok : runChunk cellData (1) plusChunk21 (998380544,[536708559912661, 542209601203233, 539330073639826, 539585603733485, 130004143446162, 130411621271795]) = some (1073741824,[404414817710342, 410325767945463, 407250357162666, 407487826962816, 74893824788720, 75252741933197]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank03Replay3
