module

public import CertificateEndpoint
import FlankBank07Verified72
import FlankBank07Verified73
import FlankBank07Verified74
import FlankBank07Verified75
import FlankBank07Verified76
import FlankBank07Verified77
import FlankBank07Verified78
import FlankBank07Verified79
import FlankBank07Verified80
import FlankBank07Verified81
import FlankBank07Verified82
import FlankBank07Verified83
import FlankBank07Verified84
import FlankBank07Verified85
import FlankBank07Verified86
import FlankBank07Verified87
import FlankBank07Verified88
import FlankBank07Verified89
import FlankBank07Verified90
import FlankBank07Verified91
import FlankBank07Verified92
import FlankBank07Verified93
import FlankBank07Verified94
import FlankBank07Verified95

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank07CoverPart3 : List Cell :=
    [⟨280985600, 281395200, 4343316435, 4343545789, 2⟩,
    ⟨281395200, 281600000, 4343337898, 4343432648, 2⟩,
    ⟨281600000, 281804800, 4343307416, 4343402096, 2⟩,
    ⟨281804800, 283443200, 4342064190, 4344371506, 2⟩,
    ⟨283443200, 285081600, 4341829581, 4344122684, 2⟩,
    ⟨285081600, 286720000, 4341597018, 4343876068, 2⟩,
    ⟨286720000, 288358400, 4341366478, 4343631636, 2⟩,
    ⟨288358400, 289177600, 4341991295, 4342653323, 2⟩,
    ⟨289177600, 289996800, 4341875142, 4342535102, 2⟩,
    ⟨289996800, 290406400, 4342006818, 4342228320, 2⟩,
    ⟨290406400, 290611200, 4342028010, 4342119790, 2⟩,
    ⟨290611200, 290816000, 4341998970, 4342090684, 2⟩,
    ⟨290816000, 291635200, 4341644354, 4342300214, 2⟩,
    ⟨291635200, 292454400, 4341529713, 4342183541, 2⟩,
    ⟨292454400, 293273600, 4341415571, 4342067378, 2⟩,
    ⟨293273600, 294092800, 4341301925, 4341951722, 2⟩,
    ⟨294092800, 294502400, 4341432116, 4341650207, 2⟩,
    ⟨294502400, 294912000, 4341375332, 4341593087, 2⟩,
    ⟨294912000, 296550400, 4340243371, 4342441368, 2⟩,
    ⟨296550400, 297369600, 4340852239, 4341494108, 2⟩,
    ⟨297369600, 297779200, 4340981271, 4341196702, 2⟩,
    ⟨297779200, 298188800, 4340925463, 4341140565, 2⟩,
    ⟨298188800, 299827200, 4339807524, 4341979696, 2⟩,
    ⟨299827200, 300236800, 4340648217, 4340861693, 2⟩]

theorem FlankBank07CoverPart3_accepted {c : Cell} (hc : c ∈ FlankBank07CoverPart3) : AcceptedCell c := by
  simp only [FlankBank07CoverPart3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank07Replay72.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay73.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay74.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay75.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay76.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay77.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay78.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay79.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay80.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay81.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay82.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay83.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay84.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay85.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay86.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay87.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay88.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay89.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay90.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay91.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay92.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay93.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay94.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay95.cell_ok⟩

end OdaniUnimodal.Replay
