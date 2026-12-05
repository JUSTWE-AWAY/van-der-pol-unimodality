module

public import FlankBank07Data246
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank07Replay246

theorem plusChunk33_ok_arith : packedRun cellData (1) plusChunk33 (1051514880,[2068150560362884, 2073812474771677, 2070849311993665, 2071113599351117, 111395320589793, 111413696906374]) = some (1073741824,[1814567096110414, 1820336466619382, 1817322305933133, 1817581135441322, 95322715694929, 95340361040901]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank07Replay246
