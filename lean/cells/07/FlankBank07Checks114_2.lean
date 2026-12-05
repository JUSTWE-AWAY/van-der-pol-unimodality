module

public import FlankBank07Data114
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank07Replay114

theorem plusChunk30_ok_arith : packedRun cellData (1) plusChunk30 (1051675648,[1711014862746744, 1713824517827152, 1712363518641198, 1712475826901655, 111275536704738, 111286300257147]) = some (1073741824,[1505192694356354, 1508056115825913, 1506569385665494, 1506679390149248, 95321731313915, 95332077042728]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank07Replay114
