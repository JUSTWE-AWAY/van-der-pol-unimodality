module

public import CertificateEndpoint
import FlankBank07Verified144
import FlankBank07Verified145
import FlankBank07Verified146
import FlankBank07Verified147
import FlankBank07Verified148
import FlankBank07Verified149
import FlankBank07Verified150
import FlankBank07Verified151
import FlankBank07Verified152
import FlankBank07Verified153
import FlankBank07Verified154
import FlankBank07Verified155
import FlankBank07Verified156
import FlankBank07Verified157
import FlankBank07Verified158
import FlankBank07Verified159
import FlankBank07Verified160
import FlankBank07Verified161
import FlankBank07Verified162
import FlankBank07Verified163
import FlankBank07Verified164
import FlankBank07Verified165
import FlankBank07Verified166
import FlankBank07Verified167

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank07CoverPart6 : List Cell :=
    [⟨334643200, 334848000, 4336418204, 4336497913, 2⟩,
    ⟨334848000, 335052800, 4336394978, 4336474641, 2⟩,
    ⟨335052800, 335872000, 4336096221, 4336657345, 2⟩,
    ⟨335872000, 336281600, 4336213098, 4336401569, 2⟩,
    ⟨336281600, 336691200, 4336167035, 4336355256, 2⟩,
    ⟨336691200, 337510400, 4335912962, 4336471099, 2⟩,
    ⟨337510400, 337920000, 4336029376, 4336216853, 2⟩,
    ⟨337920000, 338329600, 4335983667, 4336170897, 2⟩,
    ⟨338329600, 338739200, 4335938046, 4336125029, 2⟩,
    ⟨338739200, 338944000, 4335957897, 4336036676, 2⟩,
    ⟨338944000, 339148800, 4335935114, 4336013846, 2⟩,
    ⟨339148800, 339558400, 4335847066, 4336033558, 2⟩,
    ⟨339558400, 339968000, 4335801708, 4335987955, 2⟩,
    ⟨339968000, 340377600, 4335756436, 4335942439, 2⟩,
    ⟨340377600, 340787200, 4335711252, 4335897011, 2⟩,
    ⟨340787200, 341606400, 4335460946, 4336011727, 2⟩,
    ⟨341606400, 342016000, 4335576221, 4335761252, 2⟩,
    ⟨342016000, 342425600, 4335531384, 4335716173, 2⟩,
    ⟨342425600, 343244800, 4335282561, 4335830446, 2⟩,
    ⟨343244800, 343654400, 4335397388, 4335581456, 2⟩,
    ⟨343654400, 344064000, 4335352895, 4335536723, 2⟩,
    ⟨344064000, 344473600, 4335308486, 4335492076, 2⟩,
    ⟨344473600, 344678400, 4335328188, 4335405695, 2⟩,
    ⟨344678400, 344883200, 4335306011, 4335383473, 2⟩]

theorem FlankBank07CoverPart6_accepted {c : Cell} (hc : c ∈ FlankBank07CoverPart6) : AcceptedCell c := by
  simp only [FlankBank07CoverPart6, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank07Replay144.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay145.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay146.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay147.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay148.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay149.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay150.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay151.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay152.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay153.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay154.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay155.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay156.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay157.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay158.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay159.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay160.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay161.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay162.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay163.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay164.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay165.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay166.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay167.cell_ok⟩

end OdaniUnimodal.Replay
