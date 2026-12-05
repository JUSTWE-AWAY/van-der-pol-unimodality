module

public import CertificateEndpoint
import FlankBank07Verified168
import FlankBank07Verified169
import FlankBank07Verified170
import FlankBank07Verified171
import FlankBank07Verified172
import FlankBank07Verified173
import FlankBank07Verified174
import FlankBank07Verified175
import FlankBank07Verified176
import FlankBank07Verified177
import FlankBank07Verified178
import FlankBank07Verified179
import FlankBank07Verified180
import FlankBank07Verified181
import FlankBank07Verified182
import FlankBank07Verified183
import FlankBank07Verified184
import FlankBank07Verified185
import FlankBank07Verified186
import FlankBank07Verified187
import FlankBank07Verified188
import FlankBank07Verified189
import FlankBank07Verified190
import FlankBank07Verified191

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank07CoverPart7 : List Cell :=
    [⟨344883200, 345702400, 4335017541, 4335561132, 2⟩,
    ⟨345702400, 347340800, 4334229433, 4336084375, 2⟩,
    ⟨347340800, 348979200, 4334058718, 4335904304, 2⟩,
    ⟨348979200, 349798400, 4334582565, 4335119129, 2⟩,
    ⟨349798400, 350208000, 4334695646, 4334875947, 2⟩,
    ⟨350208000, 350412800, 4334715204, 4334791478, 2⟩,
    ⟨350412800, 350617600, 4334693615, 4334769846, 2⟩,
    ⟨350617600, 351436800, 4334410894, 4334944693, 2⟩,
    ⟨351436800, 351641600, 4334585979, 4334661993, 2⟩,
    ⟨351641600, 351846400, 4334564513, 4334640485, 2⟩,
    ⟨351846400, 352256000, 4334480731, 4334659883, 2⟩,
    ⟨352256000, 353075200, 4334240532, 4334771590, 2⟩,
    ⟨353075200, 353894400, 4334155838, 4334685535, 2⟩,
    ⟨353894400, 354713600, 4334071467, 4334599809, 2⟩,
    ⟨354713600, 355532800, 4333987417, 4334514411, 2⟩,
    ⟨355532800, 356352000, 4333903687, 4334429338, 2⟩,
    ⟨356352000, 356761600, 4334015088, 4334191757, 2⟩,
    ⟨356761600, 356966400, 4334034490, 4334109401, 2⟩,
    ⟨356966400, 357171200, 4334013550, 4334088420, 2⟩,
    ⟨357171200, 357580800, 4333931471, 4334107695, 2⟩,
    ⟨357580800, 357990400, 4333889781, 4334065784, 2⟩,
    ⟨357990400, 358400000, 4333848171, 4334023953, 2⟩,
    ⟨358400000, 358809600, 4333806640, 4333982201, 2⟩,
    ⟨358809600, 359628800, 4333571935, 4334092279, 2⟩]

theorem FlankBank07CoverPart7_accepted {c : Cell} (hc : c ∈ FlankBank07CoverPart7) : AcceptedCell c := by
  simp only [FlankBank07CoverPart7, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank07Replay168.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay169.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay170.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay171.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay172.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay173.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay174.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay175.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay176.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay177.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay178.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay179.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay180.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay181.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay182.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay183.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay184.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay185.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay186.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay187.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay188.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay189.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay190.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay191.cell_ok⟩

end OdaniUnimodal.Replay
