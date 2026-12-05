module

public import FlankBank05CoverPart0
public import FlankBank05CoverPart1
public import FlankBank05CoverPart2

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank05Cover : List Cell :=
  FlankBank05CoverPart0 ++ (FlankBank05CoverPart1 ++ (FlankBank05CoverPart2))

theorem FlankBank05Cover_accepted {c : Cell} (hc : c ∈ FlankBank05Cover) : AcceptedCell c := by
  simp only [FlankBank05Cover, List.mem_append] at hc
  rcases hc with h0 | h1 | h2
  · exact FlankBank05CoverPart0_accepted h0
  · exact FlankBank05CoverPart1_accepted h1
  · exact FlankBank05CoverPart2_accepted h2

#print axioms FlankBank05Cover_accepted

end OdaniUnimodal.Replay
