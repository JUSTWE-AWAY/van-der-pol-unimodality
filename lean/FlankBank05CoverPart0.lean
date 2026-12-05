module

public import CertificateEndpoint
import FlankBank05Verified0
import FlankBank05Verified1
import FlankBank05Verified2
import FlankBank05Verified3
import FlankBank05Verified4
import FlankBank05Verified5
import FlankBank05Verified6
import FlankBank05Verified7
import FlankBank05Verified8
import FlankBank05Verified9
import FlankBank05Verified10
import FlankBank05Verified11
import FlankBank05Verified12
import FlankBank05Verified13
import FlankBank05Verified14
import FlankBank05Verified15
import FlankBank05Verified16
import FlankBank05Verified17
import FlankBank05Verified18
import FlankBank05Verified19
import FlankBank05Verified20
import FlankBank05Verified21
import FlankBank05Verified22
import FlankBank05Verified23

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank05CoverPart0 : List Cell :=
    [⟨71303168, 71827456, 4395658442, 4396509126, 2⟩,
    ⟨71827456, 72351744, 4395625596, 4396478338, 2⟩,
    ⟨72351744, 72876032, 4395587315, 4396441959, 2⟩,
    ⟨72876032, 73400320, 4395543763, 4396400160, 2⟩,
    ⟨73400320, 73924608, 4395495172, 4396353066, 2⟩,
    ⟨73924608, 74448896, 4395441712, 4396300968, 2⟩,
    ⟨74448896, 74973184, 4395383500, 4396244022, 2⟩,
    ⟨74973184, 75497472, 4395320656, 4396182351, 2⟩,
    ⟨75497472, 76021760, 4395253304, 4396116074, 2⟩,
    ⟨76021760, 76546048, 4395181565, 4396045311, 2⟩,
    ⟨76546048, 77070336, 4395105560, 4395970183, 2⟩,
    ⟨77070336, 77594624, 4395025413, 4395890811, 2⟩,
    ⟨77594624, 78118912, 4394941243, 4395807314, 2⟩,
    ⟨78118912, 78643200, 4394853174, 4395719814, 2⟩,
    ⟨78643200, 79167488, 4394761327, 4395628430, 2⟩,
    ⟨79167488, 79691776, 4394665824, 4395533284, 2⟩,
    ⟨79691776, 80216064, 4394566787, 4395434496, 2⟩,
    ⟨80216064, 80740352, 4394464337, 4395332185, 2⟩,
    ⟨80740352, 81264640, 4394358596, 4395226474, 2⟩,
    ⟨81264640, 81788928, 4394249686, 4395117482, 2⟩,
    ⟨81788928, 82313216, 4394137728, 4395005331, 2⟩,
    ⟨82313216, 82837504, 4394022845, 4394890140, 2⟩,
    ⟨82837504, 83361792, 4393905158, 4394772030, 2⟩,
    ⟨83361792, 83886080, 4393784788, 4394651122, 2⟩]

theorem FlankBank05CoverPart0_accepted {c : Cell} (hc : c ∈ FlankBank05CoverPart0) : AcceptedCell c := by
  simp only [FlankBank05CoverPart0, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank05Replay0.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay1.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay2.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay3.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay4.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay5.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay6.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay7.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay8.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay9.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay10.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay11.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay12.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay13.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay14.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay15.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay16.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay17.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay18.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay19.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay20.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay21.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay22.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay23.cell_ok⟩

end OdaniUnimodal.Replay
