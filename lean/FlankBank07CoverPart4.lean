module

public import CertificateEndpoint
import FlankBank07Verified96
import FlankBank07Verified97
import FlankBank07Verified98
import FlankBank07Verified99
import FlankBank07Verified100
import FlankBank07Verified101
import FlankBank07Verified102
import FlankBank07Verified103
import FlankBank07Verified104
import FlankBank07Verified105
import FlankBank07Verified106
import FlankBank07Verified107
import FlankBank07Verified108
import FlankBank07Verified109
import FlankBank07Verified110
import FlankBank07Verified111
import FlankBank07Verified112
import FlankBank07Verified113
import FlankBank07Verified114
import FlankBank07Verified115
import FlankBank07Verified116
import FlankBank07Verified117
import FlankBank07Verified118
import FlankBank07Verified119

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank07CoverPart4 : List Cell :=
    [⟨300236800, 300646400, 4340593125, 4340806278, 2⟩,
    ⟨300646400, 301465600, 4340300939, 4340933149, 2⟩,
    ⟨301465600, 303104000, 4339379067, 4341525984, 2⟩,
    ⟨303104000, 303923200, 4339975788, 4340602332, 2⟩,
    ⟨303923200, 304742400, 4339868325, 4340493001, 2⟩,
    ⟨304742400, 305561600, 4339761317, 4340384137, 2⟩,
    ⟨305561600, 305971200, 4339887555, 4340096598, 2⟩,
    ⟨305971200, 306380800, 4339834085, 4340042818, 2⟩,
    ⟨306380800, 308019200, 4338749848, 4340859923, 2⟩,
    ⟨308019200, 308428800, 4339568425, 4339775623, 2⟩,
    ⟨308428800, 308838400, 4339515629, 4339722522, 2⟩,
    ⟨308838400, 309657600, 4339233015, 4339846708, 2⟩,
    ⟨309657600, 310476800, 4339128681, 4339740580, 2⟩,
    ⟨310476800, 311296000, 4339024783, 4339634899, 2⟩,
    ⟨311296000, 311705600, 4339149142, 4339353930, 2⟩,
    ⟨311705600, 312115200, 4339097223, 4339301714, 2⟩,
    ⟨312115200, 312934400, 4338818283, 4339424860, 2⟩,
    ⟨312934400, 313139200, 4339014280, 4339099406, 2⟩,
    ⟨313139200, 313344000, 4338988463, 4339073534, 2⟩,
    ⟨313344000, 313548800, 4338962673, 4339047689, 2⟩,
    ⟨313548800, 313753600, 4338936910, 4339021871, 2⟩,
    ⟨313753600, 314163200, 4338839246, 4339042263, 2⟩,
    ⟨314163200, 314572800, 4338787970, 4338990696, 2⟩,
    ⟨314572800, 315392000, 4338511728, 4339113075, 2⟩]

theorem FlankBank07CoverPart4_accepted {c : Cell} (hc : c ∈ FlankBank07CoverPart4) : AcceptedCell c := by
  simp only [FlankBank07CoverPart4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank07Replay96.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay97.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay98.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay99.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay100.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay101.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay102.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay103.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay104.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay105.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay106.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay107.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay108.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay109.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay110.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay111.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay112.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay113.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay114.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay115.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay116.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay117.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay118.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay119.cell_ok⟩

end OdaniUnimodal.Replay
