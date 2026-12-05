module

public import FlankBank06Data45
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank06Replay45

theorem plusChunk33_ok_arith : packedRun cellData (1) plusChunk33 (1052469632,[851399334667475, 862856302114156, 856727715147215, 857525330944889, 108018120388508, 108217176480129]) = some (1073741824,[759711226310327, 771370658809965, 765148774423228, 765930564443364, 92752042623996, 92943546650600]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank06Replay45
