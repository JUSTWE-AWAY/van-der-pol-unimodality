module

public import CertificateEndpoint
import FlankBank07Verified120
import FlankBank07Verified121
import FlankBank07Verified122
import FlankBank07Verified123
import FlankBank07Verified124
import FlankBank07Verified125
import FlankBank07Verified126
import FlankBank07Verified127
import FlankBank07Verified128
import FlankBank07Verified129
import FlankBank07Verified130
import FlankBank07Verified131
import FlankBank07Verified132
import FlankBank07Verified133
import FlankBank07Verified134
import FlankBank07Verified135
import FlankBank07Verified136
import FlankBank07Verified137
import FlankBank07Verified138
import FlankBank07Verified139
import FlankBank07Verified140
import FlankBank07Verified141
import FlankBank07Verified142
import FlankBank07Verified143

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank07CoverPart5 : List Cell :=
    [⟨315392000, 315801600, 4338634779, 4338836635, 2⟩,
    ⟨315801600, 316211200, 4338583926, 4338785493, 2⟩,
    ⟨316211200, 317030400, 4338309455, 4338907364, 2⟩,
    ⟨317030400, 317440000, 4338431991, 4338632698, 2⟩,
    ⟨317440000, 317849600, 4338381554, 4338581976, 2⟩,
    ⟨317849600, 319488000, 4337341402, 4339370132, 2⟩,
    ⟨319488000, 320307200, 4337909839, 4338500992, 2⟩,
    ⟨320307200, 321126400, 4337810946, 4338400433, 2⟩,
    ⟨321126400, 321945600, 4337712451, 4338300283, 2⟩,
    ⟨321945600, 322764800, 4337614351, 4338200537, 2⟩,
    ⟨322764800, 323584000, 4337516644, 4338101194, 2⟩,
    ⟨323584000, 323993600, 4337637160, 4337833410, 2⟩,
    ⟨323993600, 324403200, 4337588328, 4337784307, 2⟩,
    ⟨324403200, 326041600, 4336571828, 4338556826, 2⟩,
    ⟨326041600, 327680000, 4336383217, 4338357581, 2⟩,
    ⟨327680000, 329318400, 4336196074, 4338159920, 2⟩,
    ⟨329318400, 330137600, 4336748784, 4337320583, 2⟩,
    ⟨330137600, 330956800, 4336654483, 4337224730, 2⟩,
    ⟨330956800, 331776000, 4336560546, 4337129249, 2⟩,
    ⟨331776000, 332185600, 4336678615, 4336869598, 2⟩,
    ⟨332185600, 332595200, 4336631662, 4336822390, 2⟩,
    ⟨332595200, 333414400, 4336373752, 4336939397, 2⟩,
    ⟨333414400, 334233600, 4336280890, 4336845019, 2⟩,
    ⟨334233600, 334643200, 4336398240, 4336587708, 2⟩]

theorem FlankBank07CoverPart5_accepted {c : Cell} (hc : c ∈ FlankBank07CoverPart5) : AcceptedCell c := by
  simp only [FlankBank07CoverPart5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank07Replay120.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay121.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay122.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay123.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay124.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay125.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay126.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay127.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay128.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay129.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay130.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay131.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay132.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay133.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay134.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay135.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay136.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay137.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay138.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay139.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay140.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay141.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay142.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay143.cell_ok⟩

end OdaniUnimodal.Replay
