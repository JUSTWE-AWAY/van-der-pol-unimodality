module

public import CertificateEndpoint
import FlankBank02Verified24
import FlankBank02Verified25
import FlankBank02Verified26
import FlankBank02Verified27
import FlankBank02Verified28
import FlankBank02Verified29
import FlankBank02Verified30
import FlankBank02Verified31

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank02CoverPart1 : List Cell :=
    [⟨44564480, 45547520, 4381850376, 4387903576, 0⟩,
    ⟨45547520, 46530560, 4383064042, 4388915030, 0⟩,
    ⟨46530560, 47513600, 4384198444, 4389855065, 0⟩,
    ⟨47513600, 48496640, 4385256506, 4390726364, 0⟩,
    ⟨48496640, 49479680, 4386241139, 4391531617, 0⟩,
    ⟨49479680, 50462720, 4387155250, 4392273526, 0⟩,
    ⟨50462720, 51445760, 4388001734, 4392954797, 0⟩,
    ⟨51445760, 52428800, 4388783481, 4393578148, 0⟩]

theorem FlankBank02CoverPart1_accepted {c : Cell} (hc : c ∈ FlankBank02CoverPart1) : AcceptedCell c := by
  simp only [FlankBank02CoverPart1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank02Replay24.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay25.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay26.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay27.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay28.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay29.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay30.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay31.cell_ok⟩

end OdaniUnimodal.Replay
