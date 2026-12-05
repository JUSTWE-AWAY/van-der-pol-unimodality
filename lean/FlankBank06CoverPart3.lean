module

public import CertificateEndpoint
import FlankBank06Verified72
import FlankBank06Verified73
import FlankBank06Verified74
import FlankBank06Verified75
import FlankBank06Verified76
import FlankBank06Verified77
import FlankBank06Verified78
import FlankBank06Verified79
import FlankBank06Verified80
import FlankBank06Verified81
import FlankBank06Verified82
import FlankBank06Verified83
import FlankBank06Verified84
import FlankBank06Verified85
import FlankBank06Verified86
import FlankBank06Verified87
import FlankBank06Verified88
import FlankBank06Verified89
import FlankBank06Verified90
import FlankBank06Verified91
import FlankBank06Verified92
import FlankBank06Verified93
import FlankBank06Verified94
import FlankBank06Verified95

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank06CoverPart3 : List Cell :=
    [⟨163840000, 164659200, 4367620987, 4368815164, 2⟩,
    ⟨164659200, 165478400, 4367384790, 4368573193, 2⟩,
    ⟨165478400, 166297600, 4367149744, 4368332402, 2⟩,
    ⟨166297600, 167116800, 4366915859, 4368092798, 2⟩,
    ⟨167116800, 167936000, 4366683146, 4367854391, 2⟩,
    ⟨167936000, 168755200, 4366451557, 4367617198, 2⟩,
    ⟨168755200, 169574400, 4366221013, 4367381165, 2⟩,
    ⟨169574400, 170393600, 4365991542, 4367146248, 2⟩,
    ⟨170393600, 171212800, 4365763138, 4366912442, 2⟩,
    ⟨171212800, 172032000, 4365535799, 4366679744, 2⟩,
    ⟨172032000, 172851200, 4365309522, 4366448148, 2⟩,
    ⟨172851200, 173670400, 4365084302, 4366217652, 2⟩,
    ⟨173670400, 174489600, 4364860136, 4365988250, 2⟩,
    ⟨174489600, 175308800, 4364637020, 4365759939, 2⟩,
    ⟨175308800, 176128000, 4364414950, 4365532714, 2⟩,
    ⟨176128000, 176947200, 4364193924, 4365306572, 2⟩,
    ⟨176947200, 177766400, 4363973936, 4365081507, 2⟩,
    ⟨177766400, 178585600, 4363754984, 4364857517, 2⟩,
    ⟨178585600, 179404800, 4363537064, 4364634597, 2⟩,
    ⟨179404800, 180224000, 4363320173, 4364412743, 2⟩,
    ⟨180224000, 181043200, 4363104305, 4364191950, 2⟩,
    ⟨181043200, 181862400, 4362889459, 4363972215, 2⟩,
    ⟨181862400, 182681600, 4362675629, 4363753533, 2⟩,
    ⟨182681600, 183500800, 4362462813, 4363535901, 2⟩]

theorem FlankBank06CoverPart3_accepted {c : Cell} (hc : c ∈ FlankBank06CoverPart3) : AcceptedCell c := by
  simp only [FlankBank06CoverPart3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank06Replay72.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay73.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay74.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay75.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay76.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay77.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay78.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay79.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay80.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay81.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay82.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay83.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay84.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay85.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay86.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay87.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay88.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay89.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay90.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay91.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay92.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay93.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay94.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay95.cell_ok⟩

end OdaniUnimodal.Replay
