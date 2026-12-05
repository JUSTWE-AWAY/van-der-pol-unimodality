module

public import FlankBank07Data253
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank07Replay253

theorem plusChunk34_ok_arith : packedRun cellData (1) plusChunk34 (1051511424,[2077380740680896, 2080192851848459, 2078730147002453, 2078843418558201, 111401879047241, 111410095017516]) = some (1073741824,[1822780372236946, 1825646609336215, 1824158011672139, 1824268943459204, 95326555519616, 95334451143141]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank07Replay253
