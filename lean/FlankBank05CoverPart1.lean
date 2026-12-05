module

public import CertificateEndpoint
import FlankBank05Verified24
import FlankBank05Verified25
import FlankBank05Verified26
import FlankBank05Verified27
import FlankBank05Verified28
import FlankBank05Verified29
import FlankBank05Verified30
import FlankBank05Verified31
import FlankBank05Verified32
import FlankBank05Verified33
import FlankBank05Verified34
import FlankBank05Verified35
import FlankBank05Verified36
import FlankBank05Verified37
import FlankBank05Verified38
import FlankBank05Verified39
import FlankBank05Verified40
import FlankBank05Verified41
import FlankBank05Verified42
import FlankBank05Verified43
import FlankBank05Verified44
import FlankBank05Verified45
import FlankBank05Verified46
import FlankBank05Verified47

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank05CoverPart1 : List Cell :=
    [⟨83886080, 84410368, 4393661917, 4394527503, 2⟩,
    ⟨84410368, 84934656, 4393536646, 4394401417, 2⟩,
    ⟨84934656, 85458944, 4393409025, 4394272957, 2⟩,
    ⟨85458944, 85983232, 4393279105, 4394142174, 2⟩,
    ⟨85983232, 86507520, 4393146942, 4394009122, 2⟩,
    ⟨86507520, 87031808, 4393012588, 4393873853, 2⟩,
    ⟨87031808, 87556096, 4392876098, 4393736420, 2⟩,
    ⟨87556096, 88080384, 4392737525, 4393596877, 2⟩,
    ⟨88080384, 88604672, 4392596924, 4393455276, 2⟩,
    ⟨88604672, 89128960, 4392454348, 4393311670, 2⟩,
    ⟨89128960, 89653248, 4392309850, 4393166112, 2⟩,
    ⟨89653248, 90177536, 4392163484, 4393018655, 2⟩,
    ⟨90177536, 90701824, 4392015305, 4392869352, 2⟩,
    ⟨90701824, 91226112, 4391865366, 4392718256, 2⟩,
    ⟨91226112, 91750400, 4391713720, 4392565420, 2⟩,
    ⟨91750400, 92274688, 4391560421, 4392410898, 2⟩,
    ⟨92274688, 92798976, 4391405524, 4392254741, 2⟩,
    ⟨92798976, 93323264, 4391249081, 4392097003, 2⟩,
    ⟨93323264, 93847552, 4391091146, 4391937737, 2⟩,
    ⟨93847552, 94371840, 4390931773, 4391776996, 2⟩,
    ⟨94371840, 94896128, 4390771016, 4391614833, 2⟩,
    ⟨94896128, 95420416, 4390608929, 4391451302, 2⟩,
    ⟨95420416, 95944704, 4390445564, 4391286454, 2⟩,
    ⟨95944704, 96468992, 4390280976, 4391120344, 2⟩]

theorem FlankBank05CoverPart1_accepted {c : Cell} (hc : c ∈ FlankBank05CoverPart1) : AcceptedCell c := by
  simp only [FlankBank05CoverPart1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank05Replay24.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay25.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay26.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay27.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay28.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay29.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay30.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay31.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay32.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay33.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay34.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay35.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay36.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay37.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay38.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay39.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay40.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay41.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay42.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay43.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay44.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay45.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay46.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank05Replay47.cell_ok⟩

end OdaniUnimodal.Replay
