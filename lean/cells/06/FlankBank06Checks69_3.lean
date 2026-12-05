module

public import FlankBank06Data69
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank06Replay69

theorem plusChunk35_ok_arith : packedRun cellData (1) plusChunk35 (1052336960,[947964185313491, 959475298498856, 953312722600038, 954124574508442, 109014608594230, 109180805475769]) = some (1073741824,[843384382623227, 855098299554104, 848842438328981, 849638095621088, 93616878296610, 93776711976632]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank06Replay69
