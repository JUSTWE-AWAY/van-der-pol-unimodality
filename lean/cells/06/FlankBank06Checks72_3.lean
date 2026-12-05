module

public import FlankBank06Data72
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank06Replay72

theorem plusChunk31_ok_arith : packedRun cellData (1) plusChunk31 (1030899968,[1067641384715639, 1078961691770194, 1072885713788307, 1073715185377223, 125365161771319, 125534174665795]) = some (1073741824,[853887605572644, 865606527214825, 859347733263474, 860144294127323, 93701862765542, 93858326105443]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank06Replay72
