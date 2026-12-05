module

public import FlankBank03CoverPart0
public import FlankBank03CoverPart1

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank03Cover : List Cell :=
  FlankBank03CoverPart0 ++ (FlankBank03CoverPart1)

theorem FlankBank03Cover_accepted {c : Cell} (hc : c ∈ FlankBank03Cover) : AcceptedCell c := by
  simp only [FlankBank03Cover, List.mem_append] at hc
  rcases hc with h0 | h1
  · exact FlankBank03CoverPart0_accepted h0
  · exact FlankBank03CoverPart1_accepted h1

#print axioms FlankBank03Cover_accepted

end OdaniUnimodal.Replay
