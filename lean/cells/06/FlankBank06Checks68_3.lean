module

public import FlankBank06Data68
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank06Replay68

theorem plusChunk32_ok_arith : packedRun cellData (1) plusChunk32 (1052341888,[943927652407777, 955437030929367, 949275492134584, 950086989709129, 108980529373364, 109147917748804]) = some (1073741824,[839885366367325, 851597530920045, 845342710624196, 846138023869526, 93587582697190, 93748564446561]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank06Replay68
