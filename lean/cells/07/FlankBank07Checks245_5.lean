module

public import FlankBank07Data245
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank07Replay245

theorem plusChunk34_ok_arith : packedRun cellData (1) plusChunk34 (1029288704,[2324788660153680, 2327548276945747, 2326110634310699, 2326226275135980, 128365040700526, 128373639185560]) = some (1073741824,[1814666355513717, 1817532538904388, 1816043981211283, 1816154886610040, 95327771163466, 95335714180176]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank07Replay245
