module

public import FlankBank07CoverPart0
public import FlankBank07CoverPart1
public import FlankBank07CoverPart2
public import FlankBank07CoverPart3
public import FlankBank07CoverPart4
public import FlankBank07CoverPart5
public import FlankBank07CoverPart6
public import FlankBank07CoverPart7
public import FlankBank07CoverPart8
public import FlankBank07CoverPart9
public import FlankBank07CoverPart10
public import FlankBank07CoverPart11
public import FlankBank07CoverPart12
public import FlankBank07CoverPart13
public import FlankBank07CoverPart14

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank07Cover : List Cell :=
  FlankBank07CoverPart0 ++ (FlankBank07CoverPart1 ++ (FlankBank07CoverPart2 ++ (FlankBank07CoverPart3 ++ (FlankBank07CoverPart4 ++ (FlankBank07CoverPart5 ++ (FlankBank07CoverPart6 ++ (FlankBank07CoverPart7 ++ (FlankBank07CoverPart8 ++ (FlankBank07CoverPart9 ++ (FlankBank07CoverPart10 ++ (FlankBank07CoverPart11 ++ (FlankBank07CoverPart12 ++ (FlankBank07CoverPart13 ++ (FlankBank07CoverPart14))))))))))))))

theorem FlankBank07Cover_accepted {c : Cell} (hc : c ∈ FlankBank07Cover) : AcceptedCell c := by
  simp only [FlankBank07Cover, List.mem_append] at hc
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · exact FlankBank07CoverPart0_accepted h0
  · exact FlankBank07CoverPart1_accepted h1
  · exact FlankBank07CoverPart2_accepted h2
  · exact FlankBank07CoverPart3_accepted h3
  · exact FlankBank07CoverPart4_accepted h4
  · exact FlankBank07CoverPart5_accepted h5
  · exact FlankBank07CoverPart6_accepted h6
  · exact FlankBank07CoverPart7_accepted h7
  · exact FlankBank07CoverPart8_accepted h8
  · exact FlankBank07CoverPart9_accepted h9
  · exact FlankBank07CoverPart10_accepted h10
  · exact FlankBank07CoverPart11_accepted h11
  · exact FlankBank07CoverPart12_accepted h12
  · exact FlankBank07CoverPart13_accepted h13
  · exact FlankBank07CoverPart14_accepted h14

#print axioms FlankBank07Cover_accepted

end OdaniUnimodal.Replay
