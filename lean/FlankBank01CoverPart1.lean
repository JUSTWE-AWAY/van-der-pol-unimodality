module

public import CertificateEndpoint
import FlankBank01Verified24
import FlankBank01Verified25
import FlankBank01Verified26
import FlankBank01Verified27
import FlankBank01Verified28
import FlankBank01Verified29
import FlankBank01Verified30
import FlankBank01Verified31
import FlankBank01Verified32
import FlankBank01Verified33
import FlankBank01Verified34
import FlankBank01Verified35
import FlankBank01Verified36
import FlankBank01Verified37
import FlankBank01Verified38
import FlankBank01Verified39
import FlankBank01Verified40
import FlankBank01Verified41

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank01CoverPart1 : List Cell :=
    [⟨12124160, 12615680, 4306807915, 4312363765, 0⟩,
    ⟨12615680, 13107200, 4307966892, 4313412276, 0⟩,
    ⟨13107200, 13598720, 4309151217, 4314495233, 0⟩,
    ⟨13598720, 14090240, 4310359950, 4315610496, 0⟩,
    ⟨14090240, 14581760, 4311592068, 4316756010, 0⟩,
    ⟨14581760, 15073280, 4312846480, 4317929784, 0⟩,
    ⟨15073280, 15564800, 4314122035, 4319129890, 0⟩,
    ⟨15564800, 16056320, 4315417539, 4320354443, 0⟩,
    ⟨16056320, 16547840, 4316731750, 4321601604, 0⟩,
    ⟨16547840, 17039360, 4318063396, 4322869566, 0⟩,
    ⟨17039360, 17530880, 4319411171, 4324156555, 0⟩,
    ⟨17530880, 18022400, 4320773746, 4325460820, 0⟩,
    ⟨18022400, 18513920, 4322149768, 4326780635, 0⟩,
    ⟨18513920, 19005440, 4323537864, 4328114293, 0⟩,
    ⟨19005440, 19496960, 4324936645, 4329460103, 0⟩,
    ⟨19496960, 19988480, 4326344706, 4330816391, 0⟩,
    ⟨19988480, 20480000, 4327760629, 4332181494, 0⟩,
    ⟨20480000, 20971520, 4329182985, 4333553761, 0⟩]

theorem FlankBank01CoverPart1_accepted {c : Cell} (hc : c ∈ FlankBank01CoverPart1) : AcceptedCell c := by
  simp only [FlankBank01CoverPart1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank01Replay24.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay25.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay26.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay27.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay28.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay29.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay30.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay31.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay32.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay33.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay34.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay35.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay36.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay37.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay38.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay39.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay40.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay41.cell_ok⟩

end OdaniUnimodal.Replay
