module

public import FlankBank06CoverPart0
public import FlankBank06CoverPart1
public import FlankBank06CoverPart2
public import FlankBank06CoverPart3
public import FlankBank06CoverPart4
public import FlankBank06CoverPart5

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank06Cover : List Cell :=
  FlankBank06CoverPart0 ++ (FlankBank06CoverPart1 ++ (FlankBank06CoverPart2 ++ (FlankBank06CoverPart3 ++ (FlankBank06CoverPart4 ++ (FlankBank06CoverPart5)))))

theorem FlankBank06Cover_accepted {c : Cell} (hc : c ∈ FlankBank06Cover) : AcceptedCell c := by
  simp only [FlankBank06Cover, List.mem_append] at hc
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5
  · exact FlankBank06CoverPart0_accepted h0
  · exact FlankBank06CoverPart1_accepted h1
  · exact FlankBank06CoverPart2_accepted h2
  · exact FlankBank06CoverPart3_accepted h3
  · exact FlankBank06CoverPart4_accepted h4
  · exact FlankBank06CoverPart5_accepted h5

#print axioms FlankBank06Cover_accepted

end OdaniUnimodal.Replay
