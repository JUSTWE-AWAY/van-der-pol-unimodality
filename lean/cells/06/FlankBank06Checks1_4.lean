module

public import FlankBank06Data1

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank06Replay1

theorem plusChunk29_ok : runChunk cellData (1) plusChunk29 (998177024,[857116129925843, 867894396718595, 862116805905992, 862889847853124, 147116427562182, 147441547939068]) = some (1073741824,[608563258862457, 620026327510739, 613933168571667, 614652727660801, 89719141186273, 90004527490106]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank06Replay1
