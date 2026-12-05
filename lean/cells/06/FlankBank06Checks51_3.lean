module

public import FlankBank06Data51
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank06Replay51

theorem plusChunk34_ok_arith : packedRun cellData (1) plusChunk34 (1052435456,[875466911544091, 886940001504417, 880801086827865, 881603347313627, 108304834322596, 108494737579440]) = some (1073741824,[780566914522114, 792242518662379, 786010338124740, 786796658961980, 93003739000107, 93186420323659]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank06Replay51
