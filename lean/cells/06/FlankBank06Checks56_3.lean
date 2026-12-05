module

public import FlankBank06Data56
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank06Replay56

theorem plusChunk33_ok_arith : packedRun cellData (1) plusChunk33 (1031072896,[994375401797297, 1005665205874504, 999608047250771, 1000430131992783, 124684023269176, 124873845559103]) = some (1073741824,[797980021535962, 809667753229746, 803427928395711, 804217496155590, 93193829848190, 93369661501611]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank06Replay56
