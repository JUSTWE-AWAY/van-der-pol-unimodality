module

public import FlankBank07Data240
public import PackedCompactCore

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay.FlankBank07Replay240

theorem plusChunk35_ok_arith : packedRun cellData (1) plusChunk35 (1051517824,[2060741613903052, 2063553641881331, 2062091003441718, 2062204225092555, 111399367917052, 111407671877682]) = some (1073741824,[1808356003731814, 1811222143481255, 1809733618472855, 1809844502021871, 95328685633266, 95336665854311]) := by decide +kernel
end OdaniUnimodal.Replay.FlankBank07Replay240
