module

public import CertificateEndpoint
import FlankBank05Verified48
import FlankBank05Verified49
import FlankBank05Verified50
import FlankBank05Verified51
import FlankBank05Verified52
import FlankBank05Verified53
import FlankBank05Verified54
import FlankBank05Verified55
import FlankBank05Verified56
import FlankBank05Verified57
import FlankBank05Verified58
import FlankBank05Verified59
import FlankBank05Verified60
import FlankBank05Verified61
import FlankBank05Verified62
import FlankBank05Verified63

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank05CoverPart2 : List Cell :=
    [⟨96468992, 96993280, 4390115218, 4390953024, 2⟩,
    ⟨96993280, 97517568, 4389948344, 4390784548, 2⟩,
    ⟨97517568, 98041856, 4389780407, 4390614968, 2⟩,
    ⟨98041856, 98566144, 4389611461, 4390444337, 2⟩,
    ⟨98566144, 99090432, 4389441561, 4390272709, 2⟩,
    ⟨99090432, 99614720, 4389270758, 4390100137, 2⟩,
    ⟨99614720, 100139008, 4389099108, 4389926674, 2⟩,
    ⟨100139008, 100663296, 4388926663, 4389752372, 2⟩,
    ⟨100663296, 101187584, 4388753477, 4389577286, 2⟩,
    ⟨101187584, 101711872, 4388579604, 4389401467, 2⟩,
    ⟨101711872, 102236160, 4388405097, 4389224970, 2⟩,
    ⟨102236160, 102760448, 4388230010, 4389047848, 2⟩,
    ⟨102760448, 103284736, 4388054396, 4388870152, 2⟩,
    ⟨103284736, 103809024, 4387878310, 4388691938, 2⟩,
    ⟨103809024, 104333312, 4387701804, 4388513257, 2⟩,
    ⟨104333312, 104857600, 4387524932, 4388334163, 2⟩]

theorem FlankBank05CoverPart2_accepted {c : Cell} (hc : c ∈ FlankBank05CoverPart2) : AcceptedCell c := by
  simp only [FlankBank05CoverPart2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank05Replay48.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay49.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay50.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay51.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay52.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay53.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay54.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay55.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay56.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay57.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay58.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay59.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay60.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay61.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay62.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay63.cell_ok⟩

end OdaniUnimodal.Replay
