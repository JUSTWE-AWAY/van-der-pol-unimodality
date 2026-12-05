module

public import FlankBank07Data8

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank07Replay8

theorem plusChunk33_ok : runChunk cellData (1) plusChunk33 (1052028416,[1224781272435859, 1236357113422749, 1230159581648700, 1230977330240926, 110478443892170, 110588127245425]) = some (1073741824,[1083230249461626, 1095010758162539, 1088719167439133, 1089520393555849, 94806007900017, 94911405066160]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank07Replay8
