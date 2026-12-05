module

public import FlankBank06Data42
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank06Replay42

theorem plusChunk32_ok_arith : packedRun cellData (1) plusChunk32 (1052487296,[839384556086894, 850832762612249, 844709816527895, 845504852341220, 107863327272219, 108067242296212]) = some (1073741824,[749300822617057, 760951476292073, 754735211032762, 755514483336411, 92615589218387, 92811777287533]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank06Replay42
