module

public import FlankBank07Data3

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank07Replay3

theorem plusChunk33_ok : runChunk cellData (1) plusChunk33 (1030357248,[1344920236660186, 1356296202885082, 1350189920993072, 1351024980186376, 126921308829316, 127038441818354]) = some (1073741824,[1065491536847169, 1077269571011288, 1070979018055201, 1071780605978833, 94755977833900, 94864216177942]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank07Replay3
