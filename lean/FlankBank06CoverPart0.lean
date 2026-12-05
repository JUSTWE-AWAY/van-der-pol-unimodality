module

public import CertificateEndpoint
import FlankBank06Verified0
import FlankBank06Verified1
import FlankBank06Verified2
import FlankBank06Verified3
import FlankBank06Verified4
import FlankBank06Verified5
import FlankBank06Verified6
import FlankBank06Verified7
import FlankBank06Verified8
import FlankBank06Verified9
import FlankBank06Verified10
import FlankBank06Verified11
import FlankBank06Verified12
import FlankBank06Verified13
import FlankBank06Verified14
import FlankBank06Verified15
import FlankBank06Verified16
import FlankBank06Verified17
import FlankBank06Verified18
import FlankBank06Verified19
import FlankBank06Verified20
import FlankBank06Verified21
import FlankBank06Verified22
import FlankBank06Verified23

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank06CoverPart0 : List Cell :=
    [⟨104857600, 105676800, 4386841884, 4388560092, 2⟩,
    ⟨105676800, 106496000, 4386566674, 4388276099, 2⟩,
    ⟨106496000, 107315200, 4386290520, 4387991226, 2⟩,
    ⟨107315200, 108134400, 4386013490, 4387705535, 2⟩,
    ⟨108134400, 108953600, 4385735652, 4387419092, 2⟩,
    ⟨108953600, 109772800, 4385457071, 4387131960, 2⟩,
    ⟨109772800, 110592000, 4385177816, 4386844203, 2⟩,
    ⟨110592000, 111411200, 4384897953, 4386555884, 2⟩,
    ⟨111411200, 112230400, 4384617549, 4386267067, 2⟩,
    ⟨112230400, 113049600, 4384336672, 4385977817, 2⟩,
    ⟨113049600, 113868800, 4384055388, 4385688198, 2⟩,
    ⟨113868800, 114688000, 4383773764, 4385398273, 2⟩,
    ⟨114688000, 115507200, 4383491866, 4385108107, 2⟩,
    ⟨115507200, 116326400, 4383209763, 4384817764, 2⟩,
    ⟨116326400, 117145600, 4382927519, 4384527308, 2⟩,
    ⟨117145600, 117964800, 4382645201, 4384236806, 2⟩,
    ⟨117964800, 118784000, 4382362856, 4383946340, 2⟩,
    ⟨118784000, 119603200, 4382080571, 4383655954, 2⟩,
    ⟨119603200, 120422400, 4381798412, 4383365712, 2⟩,
    ⟨120422400, 121241600, 4381516448, 4383075679, 2⟩,
    ⟨121241600, 122060800, 4381234743, 4382785918, 2⟩,
    ⟨122060800, 122880000, 4380953365, 4382496496, 2⟩,
    ⟨122880000, 123699200, 4380672380, 4382207475, 2⟩,
    ⟨123699200, 124518400, 4380391855, 4381918920, 2⟩]

theorem FlankBank06CoverPart0_accepted {c : Cell} (hc : c ∈ FlankBank06CoverPart0) : AcceptedCell c := by
  simp only [FlankBank06CoverPart0, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank06Replay0.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay1.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay2.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay3.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay4.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay5.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay6.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay7.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay8.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay9.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay10.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay11.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay12.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay13.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay14.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay15.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay16.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay17.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay18.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay19.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay20.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay21.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay22.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay23.cell_ok⟩

end OdaniUnimodal.Replay
