module

public import FlankBank06Data11

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank06Replay11

theorem plusChunk27_ok : runChunk cellData (1) plusChunk27 (1031608832,[790760495403839, 801886674750891, 795936618283041, 796707083458161, 121532763088791, 121811192436333]) = some (1073741824,[642577781747404, 654101967563101, 647968065119962, 648708317544345, 90652751192271, 90911145841932]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank06Replay11
