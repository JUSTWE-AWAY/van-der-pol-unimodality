module

public import CertificateEndpoint
import FlankBank03Verified24
import FlankBank03Verified25
import FlankBank03Verified26
import FlankBank03Verified27
import FlankBank03Verified28
import FlankBank03Verified29
import FlankBank03Verified30
import FlankBank03Verified31

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank03CoverPart1 : List Cell :=
    [⟨63438848, 63897600, 4395365532, 4396163820, 0⟩,
    ⟨63897600, 64356352, 4395438924, 4396222837, 0⟩,
    ⟨64356352, 64815104, 4395505483, 4396275331, 0⟩,
    ⟨64815104, 65273856, 4395565380, 4396321475, 0⟩,
    ⟨65273856, 65732608, 4395618792, 4396361429, 0⟩,
    ⟨65732608, 66191360, 4395665882, 4396395350, 0⟩,
    ⟨66191360, 66650112, 4395706810, 4396423395, 0⟩,
    ⟨66650112, 67108864, 4395741737, 4396445715, 0⟩]

theorem FlankBank03CoverPart1_accepted {c : Cell} (hc : c ∈ FlankBank03CoverPart1) : AcceptedCell c := by
  simp only [FlankBank03CoverPart1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank03Replay24.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay25.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay26.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay27.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay28.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay29.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay30.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay31.cell_ok⟩

end OdaniUnimodal.Replay
