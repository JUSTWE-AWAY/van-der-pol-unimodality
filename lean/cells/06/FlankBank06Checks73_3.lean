module

public import FlankBank06Data73
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank06Replay73

theorem plusChunk33_ok_arith : packedRun cellData (1) plusChunk33 (1052315904,[964129913056722, 975647524142593, 969481128851932, 970294179344672, 109146930970616, 109308488950943]) = some (1073741824,[857390724863707, 869111230710188, 862851523089734, 863648341086011, 93729256669880, 93884620266810]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank06Replay73
