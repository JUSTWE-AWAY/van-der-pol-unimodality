module

public import CertificateEndpoint
import FlankBank02Verified0
import FlankBank02Verified1
import FlankBank02Verified2
import FlankBank02Verified3
import FlankBank02Verified4
import FlankBank02Verified5
import FlankBank02Verified6
import FlankBank02Verified7
import FlankBank02Verified8
import FlankBank02Verified9
import FlankBank02Verified10
import FlankBank02Verified11
import FlankBank02Verified12
import FlankBank02Verified13
import FlankBank02Verified14
import FlankBank02Verified15
import FlankBank02Verified16
import FlankBank02Verified17
import FlankBank02Verified18
import FlankBank02Verified19
import FlankBank02Verified20
import FlankBank02Verified21
import FlankBank02Verified22
import FlankBank02Verified23

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank02CoverPart0 : List Cell :=
    [⟨20971520, 21954560, 4326884991, 4340060265, 0⟩,
    ⟨21954560, 22937600, 4329896063, 4342667102, 0⟩,
    ⟨22937600, 23920640, 4332890057, 4345280634, 0⟩,
    ⟨23920640, 24903680, 4335861185, 4347888126, 0⟩,
    ⟨24903680, 25886720, 4338801913, 4350478587, 0⟩,
    ⟨25886720, 26869760, 4341704451, 4353041282, 0⟩,
    ⟨26869760, 27852800, 4344560799, 4355565690, 0⟩,
    ⟨27852800, 28835840, 4347362780, 4358041462, 0⟩,
    ⟨28835840, 29818880, 4350102073, 4360458397, 0⟩,
    ⟨29818880, 30801920, 4352770233, 4362806414, 0⟩,
    ⟨30801920, 31784960, 4355358714, 4365075536, 0⟩,
    ⟨31784960, 32768000, 4357858501, 4367259275, 0⟩,
    ⟨32768000, 33751040, 4360264369, 4369359919, 0⟩,
    ⟨33751040, 34734080, 4362576455, 4371376759, 0⟩,
    ⟨34734080, 35717120, 4364794889, 4373309056, 0⟩,
    ⟨35717120, 36700160, 4366919756, 4375156116, 0⟩,
    ⟨36700160, 37683200, 4368951096, 4376917285, 0⟩,
    ⟨37683200, 38666240, 4370888916, 4378591948, 0⟩,
    ⟨38666240, 39649280, 4372733191, 4380179518, 0⟩,
    ⟨39649280, 40632320, 4374483869, 4381679439, 0⟩,
    ⟨40632320, 41615360, 4376140873, 4383091177, 0⟩,
    ⟨41615360, 42598400, 4377704079, 4384414373, 0⟩,
    ⟨42598400, 43581440, 4379173507, 4385655740, 0⟩,
    ⟨43581440, 44564480, 4380554513, 4386818032, 0⟩]

theorem FlankBank02CoverPart0_accepted {c : Cell} (hc : c ∈ FlankBank02CoverPart0) : AcceptedCell c := by
  simp only [FlankBank02CoverPart0, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank02Replay0.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay1.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay2.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay3.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay4.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay5.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay6.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay7.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay8.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay9.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay10.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay11.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay12.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay13.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay14.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay15.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay16.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay17.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay18.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay19.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay20.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay21.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay22.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank02Replay23.cell_ok⟩

end OdaniUnimodal.Replay
