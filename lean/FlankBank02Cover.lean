module

public import FlankBank02CoverPart0
public import FlankBank02CoverPart1

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank02Cover : List Cell :=
  FlankBank02CoverPart0 ++ (FlankBank02CoverPart1)

theorem FlankBank02Cover_accepted {c : Cell} (hc : c ∈ FlankBank02Cover) : AcceptedCell c := by
  simp only [FlankBank02Cover, List.mem_append] at hc
  rcases hc with h0 | h1
  · exact FlankBank02CoverPart0_accepted h0
  · exact FlankBank02CoverPart1_accepted h1

#print axioms FlankBank02Cover_accepted

end OdaniUnimodal.Replay
