module

public import TransitionVerified0
public import TransitionVerified1
public import TransitionVerified2
public import TransitionVerified3
public import TransitionVerified4
public import TransitionVerified5
public import TransitionVerified6
public import TransitionVerified7

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OdaniUnimodal.Replay

def transitionCells : List Cell := [PeakReplay0.cellData, PeakReplay1.cellData, PeakReplay2.cellData, PeakReplay3.cellData, PeakReplay4.cellData, PeakReplay5.cellData, PeakReplay6.cellData, PeakReplay7.cellData]
theorem transitionCover_ok : coverPass 67108864 71303168 67108864 71303168 transitionCells = true := by decide +kernel
#print axioms transitionCover_ok
end OdaniUnimodal.Replay
