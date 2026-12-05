module

public import CertificateEndpoint
import FlankBank07Verified0
import FlankBank07Verified1
import FlankBank07Verified2
import FlankBank07Verified3
import FlankBank07Verified4
import FlankBank07Verified5
import FlankBank07Verified6
import FlankBank07Verified7
import FlankBank07Verified8
import FlankBank07Verified9
import FlankBank07Verified10
import FlankBank07Verified11
import FlankBank07Verified12
import FlankBank07Verified13
import FlankBank07Verified14
import FlankBank07Verified15
import FlankBank07Verified16
import FlankBank07Verified17
import FlankBank07Verified18
import FlankBank07Verified19
import FlankBank07Verified20
import FlankBank07Verified21
import FlankBank07Verified22
import FlankBank07Verified23

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank07CoverPart0 : List Cell :=
    [⟨209715200, 210534400, 4355984006, 4356915985, 2⟩,
    ⟨210534400, 211353600, 4355803400, 4356731601, 2⟩,
    ⟨211353600, 212992000, 4354435489, 4357555330, 2⟩,
    ⟨212992000, 213811200, 4355266775, 4356183796, 2⟩,
    ⟨213811200, 214630400, 4355089615, 4356002961, 2⟩,
    ⟨214630400, 215449600, 4354913306, 4355823001, 2⟩,
    ⟨215449600, 216268800, 4354737843, 4355643912, 2⟩,
    ⟨216268800, 217088000, 4354563222, 4355465690, 2⟩,
    ⟨217088000, 217907200, 4354389439, 4355288329, 2⟩,
    ⟨217907200, 219545600, 4353065624, 4356088596, 2⟩,
    ⟨219545600, 221184000, 4352731210, 4355730811, 2⟩,
    ⟨221184000, 222822400, 4352399952, 4355376507, 2⟩,
    ⟨222822400, 223641600, 4353196043, 4354070558, 2⟩,
    ⟨223641600, 224460800, 4353028804, 4353899930, 2⟩,
    ⟨224460800, 226099200, 4351746774, 4354678191, 2⟩,
    ⟨226099200, 227737600, 4351424789, 4354334102, 2⟩,
    ⟨227737600, 228556800, 4352204497, 4353059012, 2⟩,
    ⟨228556800, 229376000, 4352041983, 4352893241, 2⟩,
    ⟨229376000, 229785600, 4352202308, 4352487730, 2⟩,
    ⟨229785600, 230195200, 4352121093, 4352405976, 2⟩,
    ⟨230195200, 231014400, 4351719267, 4352564077, 2⟩,
    ⟨231014400, 232652800, 4350476854, 4353321647, 2⟩,
    ⟨232652800, 234291200, 4350166773, 4352990640, 2⟩,
    ⟨234291200, 235929600, 4349859585, 4352662808, 2⟩]

theorem FlankBank07CoverPart0_accepted {c : Cell} (hc : c ∈ FlankBank07CoverPart0) : AcceptedCell c := by
  simp only [FlankBank07CoverPart0, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank07Replay0.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay1.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay2.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay3.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay4.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay5.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay6.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay7.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay8.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay9.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay10.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay11.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay12.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay13.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay14.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay15.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay16.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay17.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay18.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay19.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay20.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay21.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay22.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay23.cell_ok⟩

end OdaniUnimodal.Replay
