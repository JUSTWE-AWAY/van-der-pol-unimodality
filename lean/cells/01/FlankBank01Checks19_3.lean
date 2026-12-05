module

public import FlankBank01Data19

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank01Replay19

theorem plusChunk22_ok : runChunk cellData (1) plusChunk22 (1028243456,[307520078385132, 312158451516959, 309741549381993, 309927058183655, 47432244529854, 48928981312676]) = some (1073741824,[284219624762949, 289189208523065, 286611010283434, 286788240205797, 20248613215292, 21620789231101]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank01Replay19
