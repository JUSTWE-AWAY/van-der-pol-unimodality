module

public import CertificateEndpoint
import FlankBank07Verified24
import FlankBank07Verified25
import FlankBank07Verified26
import FlankBank07Verified27
import FlankBank07Verified28
import FlankBank07Verified29
import FlankBank07Verified30
import FlankBank07Verified31
import FlankBank07Verified32
import FlankBank07Verified33
import FlankBank07Verified34
import FlankBank07Verified35
import FlankBank07Verified36
import FlankBank07Verified37
import FlankBank07Verified38
import FlankBank07Verified39
import FlankBank07Verified40
import FlankBank07Verified41
import FlankBank07Verified42
import FlankBank07Verified43
import FlankBank07Verified44
import FlankBank07Verified45
import FlankBank07Verified46
import FlankBank07Verified47

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank07CoverPart1 : List Cell :=
    [⟨235929600, 237568000, 4349555258, 4352338112, 2⟩,
    ⟨237568000, 239206400, 4349253757, 4352016516, 2⟩,
    ⟨239206400, 240844800, 4348955050, 4351697982, 2⟩,
    ⟨240844800, 242483200, 4348659104, 4351382471, 2⟩,
    ⟨242483200, 244121600, 4348365884, 4351069945, 2⟩,
    ⟨244121600, 245760000, 4348075358, 4350760368, 2⟩,
    ⟨245760000, 246169600, 4349099171, 4349364323, 2⟩,
    ⟨246169600, 246579200, 4349025265, 4349289943, 2⟩,
    ⟨246579200, 247398400, 4348654304, 4349439118, 2⟩,
    ⟨247398400, 248217600, 4348508445, 4349290461, 2⟩,
    ⟨248217600, 249036800, 4348363257, 4349142495, 2⟩,
    ⟨249036800, 250675200, 4347219604, 4349848950, 2⟩,
    ⟨250675200, 251494400, 4347931680, 4348702689, 2⟩,
    ⟨251494400, 252313600, 4347789133, 4348557438, 2⟩,
    ⟨252313600, 253132800, 4347647218, 4348412851, 2⟩,
    ⟨253132800, 253952000, 4347505939, 4348268916, 2⟩,
    ⟨253952000, 255590400, 4346386747, 4348962682, 2⟩,
    ⟨255590400, 257228800, 4346114021, 4348672617, 2⟩,
    ⟨257228800, 258048000, 4346808964, 4347558890, 2⟩,
    ⟨258048000, 258867200, 4346671434, 4347418795, 2⟩,
    ⟨258867200, 259686400, 4346534520, 4347279330, 2⟩,
    ⟨259686400, 260096000, 4346678724, 4346928654, 2⟩,
    ⟨260096000, 260505600, 4346610306, 4346859811, 2⟩,
    ⟨260505600, 262144000, 4345310248, 4347818060, 2⟩]

theorem FlankBank07CoverPart1_accepted {c : Cell} (hc : c ∈ FlankBank07CoverPart1) : AcceptedCell c := by
  simp only [FlankBank07CoverPart1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank07Replay24.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay25.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay26.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay27.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay28.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay29.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay30.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay31.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay32.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay33.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay34.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay35.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay36.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay37.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay38.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay39.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay40.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay41.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay42.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay43.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay44.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay45.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay46.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay47.cell_ok⟩

end OdaniUnimodal.Replay
