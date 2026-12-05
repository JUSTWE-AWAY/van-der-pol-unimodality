module

public import CertificateEndpoint
import FlankBank06Verified48
import FlankBank06Verified49
import FlankBank06Verified50
import FlankBank06Verified51
import FlankBank06Verified52
import FlankBank06Verified53
import FlankBank06Verified54
import FlankBank06Verified55
import FlankBank06Verified56
import FlankBank06Verified57
import FlankBank06Verified58
import FlankBank06Verified59
import FlankBank06Verified60
import FlankBank06Verified61
import FlankBank06Verified62
import FlankBank06Verified63
import FlankBank06Verified64
import FlankBank06Verified65
import FlankBank06Verified66
import FlankBank06Verified67
import FlankBank06Verified68
import FlankBank06Verified69
import FlankBank06Verified70
import FlankBank06Verified71

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank06CoverPart2 : List Cell :=
    [⟨144179200, 144998400, 4373608611, 4374951333, 2⟩,
    ⟨144998400, 145817600, 4373347842, 4374683918, 2⟩,
    ⟨145817600, 146636800, 4373087979, 4374417456, 2⟩,
    ⟨146636800, 147456000, 4372829032, 4374151955, 2⟩,
    ⟨147456000, 148275200, 4372571012, 4373887425, 2⟩,
    ⟨148275200, 149094400, 4372313929, 4373623875, 2⟩,
    ⟨149094400, 149913600, 4372057793, 4373361315, 2⟩,
    ⟨149913600, 150732800, 4371802615, 4373099754, 2⟩,
    ⟨150732800, 151552000, 4371548404, 4372839201, 2⟩,
    ⟨151552000, 152371200, 4371295172, 4372579666, 2⟩,
    ⟨152371200, 153190400, 4371042927, 4372321158, 2⟩,
    ⟨153190400, 154009600, 4370791681, 4372063686, 2⟩,
    ⟨154009600, 154828800, 4370541444, 4371807261, 2⟩,
    ⟨154828800, 155648000, 4370292226, 4371551890, 2⟩,
    ⟨155648000, 156467200, 4370044037, 4371297584, 2⟩,
    ⟨156467200, 157286400, 4369796887, 4371044353, 2⟩,
    ⟨157286400, 158105600, 4369550786, 4370792205, 2⟩,
    ⟨158105600, 158924800, 4369305746, 4370541150, 2⟩,
    ⟨158924800, 159744000, 4369061775, 4370291197, 2⟩,
    ⟨159744000, 160563200, 4368818884, 4370042356, 2⟩,
    ⟨160563200, 161382400, 4368577084, 4369794637, 2⟩,
    ⟨161382400, 162201600, 4368336384, 4369548049, 2⟩,
    ⟨162201600, 163020800, 4368096794, 4369302601, 2⟩,
    ⟨163020800, 163840000, 4367858325, 4369058302, 2⟩]

theorem FlankBank06CoverPart2_accepted {c : Cell} (hc : c ∈ FlankBank06CoverPart2) : AcceptedCell c := by
  simp only [FlankBank06CoverPart2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank06Replay48.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay49.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay50.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay51.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay52.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay53.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay54.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay55.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay56.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay57.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay58.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay59.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay60.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay61.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay62.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay63.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay64.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay65.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay66.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay67.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay68.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay69.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay70.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank06Replay71.cell_ok⟩

end OdaniUnimodal.Replay
