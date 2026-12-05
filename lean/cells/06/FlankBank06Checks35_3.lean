module

public import FlankBank06Data35
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank06Replay35

theorem plusChunk33_ok_arith : packedRun cellData (1) plusChunk33 (1031315456,[898826841092457, 910057617418414, 904038585207207, 904843035522908, 123497571125700, 123721836363648]) = some (1073741824,[725058953616662, 736687219156781, 730485330420273, 731258092468425, 92266547393909, 92474459262848]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank06Replay35
