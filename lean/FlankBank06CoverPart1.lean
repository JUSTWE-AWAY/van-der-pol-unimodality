module

public import CertificateEndpoint
import FlankBank06Verified24
import FlankBank06Verified25
import FlankBank06Verified26
import FlankBank06Verified27
import FlankBank06Verified28
import FlankBank06Verified29
import FlankBank06Verified30
import FlankBank06Verified31
import FlankBank06Verified32
import FlankBank06Verified33
import FlankBank06Verified34
import FlankBank06Verified35
import FlankBank06Verified36
import FlankBank06Verified37
import FlankBank06Verified38
import FlankBank06Verified39
import FlankBank06Verified40
import FlankBank06Verified41
import FlankBank06Verified42
import FlankBank06Verified43
import FlankBank06Verified44
import FlankBank06Verified45
import FlankBank06Verified46
import FlankBank06Verified47

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank06CoverPart1 : List Cell :=
    [⟨124518400, 125337600, 4380111855, 4381630896, 2⟩,
    ⟨125337600, 126156800, 4379832448, 4381343468, 2⟩,
    ⟨126156800, 126976000, 4379553709, 4381056700, 2⟩,
    ⟨126976000, 127795200, 4379275645, 4380770664, 2⟩,
    ⟨127795200, 128614400, 4378998256, 4380485379, 2⟩,
    ⟨128614400, 129433600, 4378721553, 4380200854, 2⟩,
    ⟨129433600, 130252800, 4378445547, 4379917098, 2⟩,
    ⟨130252800, 131072000, 4378170249, 4379634120, 2⟩,
    ⟨131072000, 131891200, 4377895668, 4379351928, 2⟩,
    ⟨131891200, 132710400, 4377621816, 4379070533, 2⟩,
    ⟨132710400, 133529600, 4377348703, 4378789943, 2⟩,
    ⟨133529600, 134348800, 4377076340, 4378510167, 2⟩,
    ⟨134348800, 135168000, 4376804737, 4378231215, 2⟩,
    ⟨135168000, 135987200, 4376533905, 4377953095, 2⟩,
    ⟨135987200, 136806400, 4376263854, 4377675816, 2⟩,
    ⟨136806400, 137625600, 4375994595, 4377399388, 2⟩,
    ⟨137625600, 138444800, 4375726138, 4377123820, 2⟩,
    ⟨138444800, 139264000, 4375458494, 4376849120, 2⟩,
    ⟨139264000, 140083200, 4375191672, 4376575299, 2⟩,
    ⟨140083200, 140902400, 4374925685, 4376302366, 2⟩,
    ⟨140902400, 141721600, 4374660541, 4376030329, 2⟩,
    ⟨141721600, 142540800, 4374396251, 4375759198, 2⟩,
    ⟨142540800, 143360000, 4374132826, 4375488982, 2⟩,
    ⟨143360000, 144179200, 4373870276, 4375219691, 2⟩]

theorem FlankBank06CoverPart1_accepted {c : Cell} (hc : c ∈ FlankBank06CoverPart1) : AcceptedCell c := by
  simp only [FlankBank06CoverPart1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank06Replay24.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay25.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay26.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay27.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay28.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay29.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay30.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay31.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay32.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay33.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay34.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay35.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay36.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay37.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay38.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay39.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay40.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay41.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay42.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay43.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay44.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay45.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay46.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay47.cell_ok⟩

end OdaniUnimodal.Replay
