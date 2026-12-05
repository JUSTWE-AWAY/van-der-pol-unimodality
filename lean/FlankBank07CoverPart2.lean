module

public import CertificateEndpoint
import FlankBank07Verified48
import FlankBank07Verified49
import FlankBank07Verified50
import FlankBank07Verified51
import FlankBank07Verified52
import FlankBank07Verified53
import FlankBank07Verified54
import FlankBank07Verified55
import FlankBank07Verified56
import FlankBank07Verified57
import FlankBank07Verified58
import FlankBank07Verified59
import FlankBank07Verified60
import FlankBank07Verified61
import FlankBank07Verified62
import FlankBank07Verified63
import FlankBank07Verified64
import FlankBank07Verified65
import FlankBank07Verified66
import FlankBank07Verified67
import FlankBank07Verified68
import FlankBank07Verified69
import FlankBank07Verified70
import FlankBank07Verified71

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank07CoverPart2 : List Cell :=
    [⟨262144000, 262963200, 4345992955, 4346727708, 2⟩,
    ⟨262963200, 263372800, 4346135649, 4346382219, 2⟩,
    ⟨263372800, 263782400, 4346068448, 4346314602, 2⟩,
    ⟨263782400, 265420800, 4344786188, 4347261138, 2⟩,
    ⟨265420800, 267059200, 4344527630, 4346986438, 2⟩,
    ⟨267059200, 268697600, 4344271358, 4346714212, 2⟩,
    ⟨268697600, 269516800, 4344938488, 4345653805, 2⟩,
    ⟨269516800, 269926400, 4345078288, 4345318355, 2⟩,
    ⟨269926400, 270336000, 4345013452, 4345253122, 2⟩,
    ⟨270336000, 271155200, 4344680711, 4345391304, 2⟩,
    ⟨271155200, 271564800, 4344819811, 4345058297, 2⟩,
    ⟨271564800, 271974400, 4344755552, 4344993645, 2⟩,
    ⟨271974400, 273612800, 4343516040, 4345912138, 2⟩,
    ⟨273612800, 275251200, 4343268695, 4345649566, 2⟩,
    ⟨275251200, 276070400, 4343921027, 4344617771, 2⟩,
    ⟨276070400, 276480000, 4344058086, 4344291930, 2⟩,
    ⟨276480000, 276889600, 4343995524, 4344228987, 2⟩,
    ⟨276889600, 277708800, 4343672273, 4344364504, 2⟩,
    ⟨277708800, 278118400, 4343808669, 4344041000, 2⟩,
    ⟨278118400, 278528000, 4343746661, 4343978616, 2⟩,
    ⟨278528000, 279347200, 4343425718, 4344113487, 2⟩,
    ⟨279347200, 280166400, 4343303259, 4343988815, 2⟩,
    ⟨280166400, 280576000, 4343438676, 4343668767, 2⟩,
    ⟨280576000, 280985600, 4343377487, 4343607210, 2⟩]

theorem FlankBank07CoverPart2_accepted {c : Cell} (hc : c ∈ FlankBank07CoverPart2) : AcceptedCell c := by
  simp only [FlankBank07CoverPart2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank07Replay48.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay49.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay50.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay51.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay52.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay53.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay54.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay55.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay56.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay57.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay58.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay59.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay60.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay61.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay62.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay63.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay64.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay65.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay66.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay67.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay68.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay69.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay70.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay71.cell_ok⟩

end OdaniUnimodal.Replay
