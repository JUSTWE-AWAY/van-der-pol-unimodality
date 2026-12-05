module

public import FlankBank07Data231
public import FastCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank07Replay231

theorem plusChunk35_ok_fast : fastRun cellData (1) plusChunk35 (1051525248,[2043187173147023, 2048849278259230, 2045885872853696, 2046150452660558, 111390725985968, 111409423942078]) = some (1073741824,[1792933124093838, 1798702630415132, 1795688256374066, 1795947374714821, 95325663798829, 95343618324011]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank07Replay231
