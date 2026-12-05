module

public import CertificateEndpoint
import FlankBank06Verified120
import FlankBank06Verified121
import FlankBank06Verified122
import FlankBank06Verified123
import FlankBank06Verified124
import FlankBank06Verified125
import FlankBank06Verified126
import FlankBank06Verified127
import FlankBank06Verified128

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank06CoverPart5 : List Cell :=
    [⟨202342400, 203161600, 4357649575, 4358616890, 2⟩,
    ⟨203161600, 203980800, 4357460882, 4358424164, 2⟩,
    ⟨203980800, 204800000, 4357273106, 4358232382, 2⟩,
    ⟨204800000, 205619200, 4357086243, 4358041539, 2⟩,
    ⟨205619200, 206438400, 4356900288, 4357851631, 2⟩,
    ⟨206438400, 207257600, 4356715237, 4357662655, 2⟩,
    ⟨207257600, 208076800, 4356531088, 4357474606, 2⟩,
    ⟨208076800, 208896000, 4356347836, 4357287481, 2⟩,
    ⟨208896000, 209715200, 4356165478, 4357101275, 2⟩]

theorem FlankBank06CoverPart5_accepted {c : Cell} (hc : c ∈ FlankBank06CoverPart5) : AcceptedCell c := by
  simp only [FlankBank06CoverPart5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank06Replay120.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay121.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay122.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay123.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay124.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay125.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay126.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay127.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay128.cell_ok⟩

end OdaniUnimodal.Replay
