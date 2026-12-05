module

public import CertificateEndpoint
import FlankBank07Verified192
import FlankBank07Verified193
import FlankBank07Verified194
import FlankBank07Verified195
import FlankBank07Verified196
import FlankBank07Verified197
import FlankBank07Verified198
import FlankBank07Verified199
import FlankBank07Verified200
import FlankBank07Verified201
import FlankBank07Verified202
import FlankBank07Verified203
import FlankBank07Verified204
import FlankBank07Verified205
import FlankBank07Verified206
import FlankBank07Verified207
import FlankBank07Verified208
import FlankBank07Verified209
import FlankBank07Verified210
import FlankBank07Verified211
import FlankBank07Verified212
import FlankBank07Verified213
import FlankBank07Verified214
import FlankBank07Verified215

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank07CoverPart8 : List Cell :=
    [⟨359628800, 360038400, 4333682520, 4333857422, 2⟩,
    ⟨360038400, 360448000, 4333641304, 4333815988, 2⟩,
    ⟨360448000, 361267200, 4333407942, 4333925667, 2⟩,
    ⟨361267200, 361676800, 4333518124, 4333692154, 2⟩,
    ⟨361676800, 362086400, 4333477219, 4333651033, 2⟩,
    ⟨362086400, 362496000, 4333436392, 4333609990, 2⟩,
    ⟨362496000, 362905600, 4333395642, 4333569025, 2⟩,
    ⟨362905600, 363724800, 4333164270, 4333678114, 2⟩,
    ⟨363724800, 364134400, 4333273855, 4333446593, 2⟩,
    ⟨364134400, 364544000, 4333233412, 4333405937, 2⟩,
    ⟨364544000, 365363200, 4333003352, 4333514637, 2⟩,
    ⟨365363200, 366182400, 4332923347, 4333433362, 2⟩,
    ⟨366182400, 366592000, 4333032342, 4333203806, 2⟩,
    ⟨366592000, 367001600, 4332992355, 4333163609, 2⟩,
    ⟨367001600, 367820800, 4332764240, 4333271731, 2⟩,
    ⟨367820800, 368230400, 4332872845, 4333043470, 2⟩,
    ⟨368230400, 368435200, 4332891985, 4332964629, 2⟩,
    ⟨368435200, 368640000, 4332872128, 4332944733, 2⟩,
    ⟨368640000, 369459200, 4332606325, 4333111315, 2⟩,
    ⟨369459200, 369664000, 4332773121, 4332845531, 2⟩,
    ⟨369664000, 369868800, 4332753375, 4332825746, 2⟩,
    ⟨369868800, 370278400, 4332675155, 4332844741, 2⟩,
    ⟨370278400, 371916800, 4331799919, 4333523159, 2⟩,
    ⟨371916800, 372736000, 4332294027, 4332794084, 2⟩]

theorem FlankBank07CoverPart8_accepted {c : Cell} (hc : c ∈ FlankBank07CoverPart8) : AcceptedCell c := by
  simp only [FlankBank07CoverPart8, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank07Replay192.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay193.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay194.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay195.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay196.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay197.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay198.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay199.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay200.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay201.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay202.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay203.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay204.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay205.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay206.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay207.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay208.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay209.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay210.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay211.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay212.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay213.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay214.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay215.cell_ok⟩

end OdaniUnimodal.Replay
