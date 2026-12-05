module

public import FlankBank01CoverPart0
public import FlankBank01CoverPart1

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank01Cover : List Cell :=
  FlankBank01CoverPart0 ++ (FlankBank01CoverPart1)

theorem FlankBank01Cover_accepted {c : Cell} (hc : c ∈ FlankBank01Cover) : AcceptedCell c := by
  simp only [FlankBank01Cover, List.mem_append] at hc
  rcases hc with h0 | h1
  · exact FlankBank01CoverPart0_accepted h0
  · exact FlankBank01CoverPart1_accepted h1

#print axioms FlankBank01Cover_accepted

end OdaniUnimodal.Replay
