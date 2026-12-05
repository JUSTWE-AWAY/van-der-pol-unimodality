module

public import CertificateEndpoint
import FlankBank07Verified216
import FlankBank07Verified217
import FlankBank07Verified218
import FlankBank07Verified219
import FlankBank07Verified220
import FlankBank07Verified221
import FlankBank07Verified222
import FlankBank07Verified223
import FlankBank07Verified224
import FlankBank07Verified225
import FlankBank07Verified226
import FlankBank07Verified227
import FlankBank07Verified228
import FlankBank07Verified229
import FlankBank07Verified230
import FlankBank07Verified231
import FlankBank07Verified232
import FlankBank07Verified233
import FlankBank07Verified234
import FlankBank07Verified235
import FlankBank07Verified236
import FlankBank07Verified237
import FlankBank07Verified238
import FlankBank07Verified239

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank07CoverPart9 : List Cell :=
    [⟨372736000, 373555200, 4332216680, 4332715518, 2⟩,
    ⟨373555200, 373964800, 4332323949, 4332491695, 2⟩,
    ⟨373964800, 374169600, 4332342962, 4332414528, 2⟩,
    ⟨374169600, 374374400, 4332323619, 4332395147, 2⟩,
    ⟨374374400, 375193600, 4332062848, 4332559265, 2⟩,
    ⟨375193600, 375603200, 4332169742, 4332336684, 2⟩,
    ⟨375603200, 376012800, 4332131370, 4332298111, 2⟩,
    ⟨376012800, 376422400, 4332093069, 4332259610, 2⟩,
    ⟨376422400, 376627200, 4332112029, 4332183143, 2⟩,
    ⟨376627200, 376832000, 4332092900, 4332163977, 2⟩,
    ⟨376832000, 377651200, 4331834235, 4332327062, 2⟩,
    ⟨377651200, 378060800, 4331940573, 4332106321, 2⟩,
    ⟨378060800, 378265600, 4331959497, 4332030314, 2⟩,
    ⟨378265600, 378470400, 4331940510, 4332011290, 2⟩,
    ⟨378470400, 378880000, 4331864748, 4332030102, 2⟩,
    ⟨378880000, 379289600, 4331826941, 4331992098, 2⟩,
    ⟨379289600, 379699200, 4331789203, 4331954165, 2⟩,
    ⟨379699200, 380108800, 4331751535, 4331916302, 2⟩,
    ⟨380108800, 380313600, 4331770416, 4331840865, 2⟩,
    ⟨380313600, 380518400, 4331751603, 4331822016, 2⟩,
    ⟨380518400, 380928000, 4331676408, 4331840785, 2⟩,
    ⟨380928000, 381337600, 4331638948, 4331803131, 2⟩,
    ⟨381337600, 381747200, 4331601557, 4331765546, 2⟩,
    ⟨381747200, 382156800, 4331564235, 4331728031, 2⟩]

theorem FlankBank07CoverPart9_accepted {c : Cell} (hc : c ∈ FlankBank07CoverPart9) : AcceptedCell c := by
  simp only [FlankBank07CoverPart9, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank07Replay216.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay217.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay218.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay219.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay220.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay221.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay222.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay223.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay224.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay225.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay226.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay227.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay228.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay229.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay230.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay231.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay232.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay233.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay234.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay235.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay236.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay237.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay238.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay239.cell_ok⟩

end OdaniUnimodal.Replay
