module

public import FlankBank03Data11

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank03Replay11

theorem plusChunk20_ok : runChunk cellData (1) plusChunk20 (1031998464,[495653712972881, 501353303672187, 498388245599529, 498616590876095, 106404427584535, 106748297528713]) = some (1073741824,[418075012386373, 424012701205234, 420933124727723, 421152458418937, 76901576331502, 77221377239040]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank03Replay11
