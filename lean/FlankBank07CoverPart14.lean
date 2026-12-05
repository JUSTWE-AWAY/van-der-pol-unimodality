module

public import CertificateEndpoint
import FlankBank07Verified336
import FlankBank07Verified337
import FlankBank07Verified338

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank07CoverPart14 : List Cell :=
    [⟨418611200, 418816000, 4328513770, 4328578127, 2⟩,
    ⟨418816000, 419020800, 4328497818, 4328562147, 2⟩,
    ⟨419020800, 419430400, 4328432015, 4328580101, 2⟩]

theorem FlankBank07CoverPart14_accepted {c : Cell} (hc : c ∈ FlankBank07CoverPart14) : AcceptedCell c := by
  simp only [FlankBank07CoverPart14, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank07Replay336.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay337.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay338.cell_ok⟩

end OdaniUnimodal.Replay
