module

public import CertificateEndpoint
import FlankBank03Verified0
import FlankBank03Verified1
import FlankBank03Verified2
import FlankBank03Verified3
import FlankBank03Verified4
import FlankBank03Verified5
import FlankBank03Verified6
import FlankBank03Verified7
import FlankBank03Verified8
import FlankBank03Verified9
import FlankBank03Verified10
import FlankBank03Verified11
import FlankBank03Verified12
import FlankBank03Verified13
import FlankBank03Verified14
import FlankBank03Verified15
import FlankBank03Verified16
import FlankBank03Verified17
import FlankBank03Verified18
import FlankBank03Verified19
import FlankBank03Verified20
import FlankBank03Verified21
import FlankBank03Verified22
import FlankBank03Verified23

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank03CoverPart0 : List Cell :=
    [⟨52428800, 52887552, 4391030489, 4392286881, 0⟩,
    ⟨52887552, 53346304, 4391330844, 4392563275, 0⟩,
    ⟨53346304, 53805056, 4391619085, 4392827998, 0⟩,
    ⟨53805056, 54263808, 4391895443, 4393081281, 0⟩,
    ⟨54263808, 54722560, 4392160151, 4393323351, 0⟩,
    ⟨54722560, 55181312, 4392413441, 4393554440, 0⟩,
    ⟨55181312, 55640064, 4392655547, 4393774777, 0⟩,
    ⟨55640064, 56098816, 4392886700, 4393984592, 0⟩,
    ⟨56098816, 56557568, 4393107133, 4394184114, 0⟩,
    ⟨56557568, 57016320, 4393317078, 4394373573, 0⟩,
    ⟨57016320, 57475072, 4393516767, 4394553199, 0⟩,
    ⟨57475072, 57933824, 4393706434, 4394723223, 0⟩,
    ⟨57933824, 58392576, 4393886309, 4394883873, 0⟩,
    ⟨58392576, 58851328, 4394056626, 4395035380, 0⟩,
    ⟨58851328, 59310080, 4394217616, 4395177974, 0⟩,
    ⟨59310080, 59768832, 4394369511, 4395311885, 0⟩,
    ⟨59768832, 60227584, 4394512544, 4395437343, 0⟩,
    ⟨60227584, 60686336, 4394646947, 4395554578, 0⟩,
    ⟨60686336, 61145088, 4394772951, 4395663821, 0⟩,
    ⟨61145088, 61603840, 4394890789, 4395765301, 0⟩,
    ⟨61603840, 62062592, 4395000693, 4395859248, 0⟩,
    ⟨62062592, 62521344, 4395102894, 4395945894, 0⟩,
    ⟨62521344, 62980096, 4395197624, 4396025467, 0⟩,
    ⟨62980096, 63438848, 4395285130, 4396098106, 0⟩]

theorem FlankBank03CoverPart0_accepted {c : Cell} (hc : c ∈ FlankBank03CoverPart0) : AcceptedCell c := by
  simp only [FlankBank03CoverPart0, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank03Replay0.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay1.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay2.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay3.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay4.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay5.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay6.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay7.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay8.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay9.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay10.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay11.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay12.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay13.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay14.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay15.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay16.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay17.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay18.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay19.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay20.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay21.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay22.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank03Replay23.cell_ok⟩

end OdaniUnimodal.Replay
