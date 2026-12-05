module

public import FlankBank07Data52
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank07Replay52

theorem plusChunk35_ok_arith : packedRun cellData (1) plusChunk35 (1051842944,[1462929224400293, 1487239784374916, 1473705297791366, 1476456509165880, 110908322732769, 111166699296546]) = some (1073741824,[1288741213655453, 1313441221127446, 1299740091769339, 1302435282037627, 95087804080402, 95335883342244]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank07Replay52
