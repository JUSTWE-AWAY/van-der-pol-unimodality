module

public import FlankBank06Data77
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank06Replay77

theorem plusChunk32_ok_arith : packedRun cellData (1) plusChunk32 (1030849280,[1090603808693325, 1101931415523323, 1095851227896163, 1096681889402600, 125547204226799, 125710433941837]) = some (1073741824,[871413308305295, 883139787843100, 876876693029142, 877674366299314, 93834410606893, 93985494091065]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank06Replay77
