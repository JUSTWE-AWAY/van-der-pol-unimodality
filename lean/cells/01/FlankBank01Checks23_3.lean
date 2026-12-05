module

public import FlankBank01Data23

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank01Replay23

theorem plusChunk21_ok : runChunk cellData (1) plusChunk21 (961290240,[348391919283757, 352757244754063, 350459733699249, 350679575341944, 97367589042002, 98978117691836]) = some (1073741824,[286430580136440, 291510339465270, 288868025533504, 289063766919346, 24101375990716, 25402360791070]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank01Replay23
