module

public import CertificateEndpoint
import FlankBank01Verified0
import FlankBank01Verified1
import FlankBank01Verified2
import FlankBank01Verified3
import FlankBank01Verified4
import FlankBank01Verified5
import FlankBank01Verified6
import FlankBank01Verified7
import FlankBank01Verified8
import FlankBank01Verified9
import FlankBank01Verified10
import FlankBank01Verified11
import FlankBank01Verified12
import FlankBank01Verified13
import FlankBank01Verified14
import FlankBank01Verified15
import FlankBank01Verified16
import FlankBank01Verified17
import FlankBank01Verified18
import FlankBank01Verified19
import FlankBank01Verified20
import FlankBank01Verified21
import FlankBank01Verified22
import FlankBank01Verified23

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank01CoverPart0 : List Cell :=
    [⟨5242880, 5365760, 4297403597, 4298190555, 0⟩,
    ⟨5365760, 5488640, 4297539251, 4298317046, 0⟩,
    ⟨5488640, 5611520, 4297677502, 4298446698, 0⟩,
    ⟨5611520, 5734400, 4297818355, 4298579480, 0⟩,
    ⟨5734400, 5857280, 4297961813, 4298715359, 0⟩,
    ⟨5857280, 5980160, 4298107880, 4298854306, 0⟩,
    ⟨5980160, 6225920, 4297466661, 4299933623, 0⟩,
    ⟨6225920, 6471680, 4297799967, 4300204047, 0⟩,
    ⟨6471680, 6717440, 4298141525, 4300488413, 0⟩,
    ⟨6717440, 6963200, 4298491536, 4300786292, 0⟩,
    ⟨6963200, 7208960, 4298850160, 4301097299, 0⟩,
    ⟨7208960, 7454720, 4299217518, 4301421087, 0⟩,
    ⟨7454720, 7700480, 4299593702, 4301757339, 0⟩,
    ⟨7700480, 7946240, 4299978778, 4302105763, 0⟩,
    ⟨7946240, 8192000, 4300372791, 4302466088, 0⟩,
    ⟨8192000, 8437760, 4300775765, 4302838064, 0⟩,
    ⟨8437760, 8683520, 4301187711, 4303221456, 0⟩,
    ⟨8683520, 9175040, 4299446943, 4306192962, 0⟩,
    ⟨9175040, 9666560, 4300419331, 4306930805, 0⟩,
    ⟨9666560, 10158080, 4301416759, 4307721094, 0⟩,
    ⟨10158080, 10649600, 4302440316, 4308560932, 0⟩,
    ⟨10649600, 11141120, 4303490856, 4309447922, 0⟩,
    ⟨11141120, 11632640, 4304569250, 4310379155, 0⟩,
    ⟨11632640, 12124160, 4305675127, 4311351938, 0⟩]

theorem FlankBank01CoverPart0_accepted {c : Cell} (hc : c ∈ FlankBank01CoverPart0) : AcceptedCell c := by
  simp only [FlankBank01CoverPart0, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank01Replay0.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay1.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay2.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay3.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay4.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay5.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay6.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay7.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay8.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay9.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay10.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay11.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay12.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay13.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay14.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay15.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay16.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay17.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay18.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay19.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay20.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay21.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay22.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank01Replay23.cell_ok⟩

end OdaniUnimodal.Replay
