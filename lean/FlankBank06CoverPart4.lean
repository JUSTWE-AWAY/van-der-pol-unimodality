module

public import CertificateEndpoint
import FlankBank06Verified96
import FlankBank06Verified97
import FlankBank06Verified98
import FlankBank06Verified99
import FlankBank06Verified100
import FlankBank06Verified101
import FlankBank06Verified102
import FlankBank06Verified103
import FlankBank06Verified104
import FlankBank06Verified105
import FlankBank06Verified106
import FlankBank06Verified107
import FlankBank06Verified108
import FlankBank06Verified109
import FlankBank06Verified110
import FlankBank06Verified111
import FlankBank06Verified112
import FlankBank06Verified113
import FlankBank06Verified114
import FlankBank06Verified115
import FlankBank06Verified116
import FlankBank06Verified117
import FlankBank06Verified118
import FlankBank06Verified119

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank06CoverPart4 : List Cell :=
    [⟨183500800, 184320000, 4362251007, 4363319314, 2⟩,
    ⟨184320000, 185139200, 4362040206, 4363103768, 2⟩,
    ⟨185139200, 185958400, 4361830408, 4362889259, 2⟩,
    ⟨185958400, 186777600, 4361621609, 4362675783, 2⟩,
    ⟨186777600, 187596800, 4361413804, 4362463335, 2⟩,
    ⟨187596800, 188416000, 4361206990, 4362251913, 2⟩,
    ⟨188416000, 189235200, 4361001164, 4362041511, 2⟩,
    ⟨189235200, 190054400, 4360796322, 4361832125, 2⟩,
    ⟨190054400, 190873600, 4360592459, 4361623753, 2⟩,
    ⟨190873600, 191692800, 4360389573, 4361416388, 2⟩,
    ⟨191692800, 192512000, 4360187659, 4361210028, 2⟩,
    ⟨192512000, 193331200, 4359986714, 4361004668, 2⟩,
    ⟨193331200, 194150400, 4359786734, 4360800304, 2⟩,
    ⟨194150400, 194969600, 4359587716, 4360596933, 2⟩,
    ⟨194969600, 195788800, 4359389655, 4360394549, 2⟩,
    ⟨195788800, 196608000, 4359192547, 4360193150, 2⟩,
    ⟨196608000, 197427200, 4358996390, 4359992730, 2⟩,
    ⟨197427200, 197836800, 4359179786, 4359513164, 2⟩,
    ⟨197836800, 198246400, 4359081709, 4359414392, 2⟩,
    ⟨198246400, 199065600, 4358606911, 4359594814, 2⟩,
    ⟨199065600, 199884800, 4358413581, 4359397310, 2⟩,
    ⟨199884800, 200704000, 4358221186, 4359200770, 2⟩,
    ⟨200704000, 201523200, 4358029723, 4359005189, 2⟩,
    ⟨201523200, 202342400, 4357839187, 4358810564, 2⟩]

theorem FlankBank06CoverPart4_accepted {c : Cell} (hc : c ∈ FlankBank06CoverPart4) : AcceptedCell c := by
  simp only [FlankBank06CoverPart4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank06Replay96.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay97.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay98.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay99.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay100.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay101.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay102.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay103.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay104.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay105.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay106.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay107.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay108.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay109.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay110.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay111.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay112.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay113.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay114.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay115.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay116.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay117.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay118.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay119.cell_ok⟩

end OdaniUnimodal.Replay
