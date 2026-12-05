module

public import FlankBank06Data36
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank06Replay36

theorem plusChunk33_ok_arith : packedRun cellData (1) plusChunk33 (1052522816,[815400208012614, 826829406279586, 820718731772446, 821508107160662, 107529221192265, 107743484606355]) = some (1073741824,[728517659331428, 740149292428021, 733945238738765, 734718984753879, 92319202227408, 92525366601158]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank06Replay36
