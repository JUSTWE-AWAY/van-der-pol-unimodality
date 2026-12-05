module

public import CertificateEndpoint
import FlankBank07Verified312
import FlankBank07Verified313
import FlankBank07Verified314
import FlankBank07Verified315
import FlankBank07Verified316
import FlankBank07Verified317
import FlankBank07Verified318
import FlankBank07Verified319
import FlankBank07Verified320
import FlankBank07Verified321
import FlankBank07Verified322
import FlankBank07Verified323
import FlankBank07Verified324
import FlankBank07Verified325
import FlankBank07Verified326
import FlankBank07Verified327
import FlankBank07Verified328
import FlankBank07Verified329
import FlankBank07Verified330
import FlankBank07Verified331
import FlankBank07Verified332
import FlankBank07Verified333
import FlankBank07Verified334
import FlankBank07Verified335

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank07CoverPart13 : List Cell :=
    [⟨407961600, 408780800, 4329144055, 4329595480, 2⟩,
    ⟨408780800, 409600000, 4329078011, 4329528443, 2⟩,
    ⟨409600000, 410009600, 4329177611, 4329329330, 2⟩,
    ⟨410009600, 410419200, 4329144592, 4329296149, 2⟩,
    ⟨410419200, 410624000, 4329162819, 4329228345, 2⟩,
    ⟨410624000, 410828800, 4329146326, 4329211822, 2⟩,
    ⟨410828800, 411238400, 4329078721, 4329229955, 2⟩,
    ⟨411238400, 411443200, 4329096930, 4329162337, 2⟩,
    ⟨411443200, 411648000, 4329080493, 4329145869, 2⟩,
    ⟨411648000, 411852800, 4329064070, 4329129416, 2⟩,
    ⟨411852800, 412057600, 4329047660, 4329112977, 2⟩,
    ⟨412057600, 412467200, 4328980332, 4329131083, 2⟩,
    ⟨412467200, 412672000, 4328998514, 4329063742, 2⟩,
    ⟨412672000, 412876800, 4328982160, 4329047358, 2⟩,
    ⟨412876800, 413696000, 4328751126, 4329196666, 2⟩,
    ⟨413696000, 414515200, 4328686406, 4329130982, 2⟩,
    ⟨414515200, 414924800, 4328785037, 4328934833, 2⟩,
    ⟨414924800, 415129600, 4328803164, 4328868039, 2⟩,
    ⟨415129600, 415334400, 4328786973, 4328851819, 2⟩,
    ⟨415334400, 415744000, 4328720373, 4328869854, 2⟩,
    ⟨415744000, 416153600, 4328688121, 4328837446, 2⟩,
    ⟨416153600, 416972800, 4328493533, 4328935244, 2⟩,
    ⟨416972800, 417792000, 4328429667, 4328870431, 2⟩,
    ⟨417792000, 418611200, 4328366010, 4328805833, 2⟩]

theorem FlankBank07CoverPart13_accepted {c : Cell} (hc : c ∈ FlankBank07CoverPart13) : AcceptedCell c := by
  simp only [FlankBank07CoverPart13, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank07Replay312.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay313.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay314.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay315.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay316.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay317.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay318.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay319.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay320.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay321.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay322.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay323.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay324.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay325.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay326.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay327.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay328.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay329.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay330.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay331.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay332.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay333.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay334.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay335.cell_ok⟩

end OdaniUnimodal.Replay
