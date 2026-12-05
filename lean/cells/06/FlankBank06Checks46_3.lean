module

public import FlankBank06Data46
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank06Replay46

theorem plusChunk33_ok_arith : packedRun cellData (1) plusChunk33 (1052464128,[855405846077727, 866865631036109, 860735234013959, 861533671626052, 108067748339499, 108265228022072]) = some (1073741824,[763184006592552, 774846260786230, 768622573986290, 769405166075473, 92795902781691, 92985887293497]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank06Replay46
