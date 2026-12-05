module

public import CertificateEndpoint
import FlankBank07Verified288
import FlankBank07Verified289
import FlankBank07Verified290
import FlankBank07Verified291
import FlankBank07Verified292
import FlankBank07Verified293
import FlankBank07Verified294
import FlankBank07Verified295
import FlankBank07Verified296
import FlankBank07Verified297
import FlankBank07Verified298
import FlankBank07Verified299
import FlankBank07Verified300
import FlankBank07Verified301
import FlankBank07Verified302
import FlankBank07Verified303
import FlankBank07Verified304
import FlankBank07Verified305
import FlankBank07Verified306
import FlankBank07Verified307
import FlankBank07Verified308
import FlankBank07Verified309
import FlankBank07Verified310
import FlankBank07Verified311

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank07CoverPart12 : List Cell :=
    [⟨398131200, 398950400, 4329954603, 4330418315, 2⟩,
    ⟨398950400, 399360000, 4330056357, 4330212454, 2⟩,
    ⟨399360000, 399769600, 4330021818, 4330177741, 2⟩,
    ⟨399769600, 400588800, 4329817148, 4330278763, 2⟩,
    ⟨400588800, 401408000, 4329748781, 4330209356, 2⟩,
    ⟨401408000, 401612800, 4329902692, 4329969582, 2⟩,
    ⟨401612800, 401817600, 4329885561, 4329952420, 2⟩,
    ⟨401817600, 402227200, 4329815854, 4329970744, 2⟩,
    ⟨402227200, 403046400, 4329612763, 4330071271, 2⟩,
    ⟨403046400, 403456000, 4329713680, 4329868059, 2⟩,
    ⟨403456000, 403660800, 4329732059, 4329798632, 2⟩,
    ⟨403660800, 403865600, 4329715077, 4329781619, 2⟩,
    ⟨403865600, 404275200, 4329645859, 4329799900, 2⟩,
    ⟨404275200, 404684800, 4329612037, 4329765909, 2⟩,
    ⟨404684800, 405504000, 4329410502, 4329865945, 2⟩,
    ⟨405504000, 405708800, 4329562903, 4329629163, 2⟩,
    ⟨405708800, 405913600, 4329546068, 4329612297, 2⟩,
    ⟨405913600, 406118400, 4329529247, 4329595445, 2⟩,
    ⟨406118400, 406323200, 4329512441, 4329578608, 2⟩,
    ⟨406323200, 406732800, 4329443801, 4329596837, 2⟩,
    ⟨406732800, 406937600, 4329462109, 4329528183, 2⟩,
    ⟨406937600, 407142400, 4329445360, 4329511404, 2⟩,
    ⟨407142400, 407552000, 4329376911, 4329529615, 2⟩,
    ⟨407552000, 407961600, 4329343552, 4329496091, 2⟩]

theorem FlankBank07CoverPart12_accepted {c : Cell} (hc : c ∈ FlankBank07CoverPart12) : AcceptedCell c := by
  simp only [FlankBank07CoverPart12, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank07Replay288.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay289.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay290.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay291.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay292.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay293.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay294.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay295.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay296.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay297.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay298.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay299.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay300.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay301.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay302.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay303.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay304.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay305.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay306.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay307.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay308.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay309.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay310.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay311.cell_ok⟩

end OdaniUnimodal.Replay
