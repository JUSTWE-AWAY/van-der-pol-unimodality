module

public import CertificateEndpoint
import FlankBank07Verified264
import FlankBank07Verified265
import FlankBank07Verified266
import FlankBank07Verified267
import FlankBank07Verified268
import FlankBank07Verified269
import FlankBank07Verified270
import FlankBank07Verified271
import FlankBank07Verified272
import FlankBank07Verified273
import FlankBank07Verified274
import FlankBank07Verified275
import FlankBank07Verified276
import FlankBank07Verified277
import FlankBank07Verified278
import FlankBank07Verified279
import FlankBank07Verified280
import FlankBank07Verified281
import FlankBank07Verified282
import FlankBank07Verified283
import FlankBank07Verified284
import FlankBank07Verified285
import FlankBank07Verified286
import FlankBank07Verified287

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank07CoverPart11 : List Cell :=
    [⟨389120000, 389324800, 4330958783, 4331027668, 2⟩,
    ⟨389324800, 389529600, 4330940712, 4331009563, 2⟩,
    ⟨389529600, 389939200, 4330867929, 4331028144, 2⟩,
    ⟨389939200, 390348800, 4330831943, 4330991974, 2⟩,
    ⟨390348800, 390553600, 4330850604, 4330919283, 2⟩,
    ⟨390553600, 390758400, 4330832631, 4330901275, 2⟩,
    ⟨390758400, 391577600, 4330585352, 4331058746, 2⟩,
    ⟨391577600, 391987200, 4330688647, 4330847947, 2⟩,
    ⟨391987200, 392192000, 4330707273, 4330775679, 2⟩,
    ⟨392192000, 392396800, 4330689429, 4330757801, 2⟩,
    ⟨392396800, 392806400, 4330617385, 4330776322, 2⟩,
    ⟨392806400, 393216000, 4330581850, 4330740606, 2⟩,
    ⟨393216000, 393625600, 4330546378, 4330704954, 2⟩,
    ⟨393625600, 394035200, 4330510970, 4330669366, 2⟩,
    ⟨394035200, 394240000, 4330529552, 4330597621, 2⟩,
    ⟨394240000, 394444800, 4330511867, 4330579903, 2⟩,
    ⟨394444800, 394649600, 4330494198, 4330562200, 2⟩,
    ⟨394649600, 394854400, 4330476545, 4330544514, 2⟩,
    ⟨394854400, 395673600, 4330232441, 4330700406, 2⟩,
    ⟨395673600, 396083200, 4330334875, 4330492378, 2⟩,
    ⟨396083200, 396492800, 4330299844, 4330457170, 2⟩,
    ⟨396492800, 396902400, 4330264875, 4330422024, 2⟩,
    ⟨396902400, 397312000, 4330229968, 4330386941, 2⟩,
    ⟨397312000, 398131200, 4330023694, 4330488462, 2⟩]

theorem FlankBank07CoverPart11_accepted {c : Cell} (hc : c ∈ FlankBank07CoverPart11) : AcceptedCell c := by
  simp only [FlankBank07CoverPart11, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank07Replay264.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay265.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay266.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay267.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay268.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay269.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay270.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay271.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay272.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay273.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay274.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay275.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay276.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay277.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay278.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay279.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay280.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay281.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay282.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay283.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay284.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay285.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay286.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay287.cell_ok⟩

end OdaniUnimodal.Replay
