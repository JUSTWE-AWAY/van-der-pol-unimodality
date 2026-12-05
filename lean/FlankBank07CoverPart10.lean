module

public import CertificateEndpoint
import FlankBank07Verified240
import FlankBank07Verified241
import FlankBank07Verified242
import FlankBank07Verified243
import FlankBank07Verified244
import FlankBank07Verified245
import FlankBank07Verified246
import FlankBank07Verified247
import FlankBank07Verified248
import FlankBank07Verified249
import FlankBank07Verified250
import FlankBank07Verified251
import FlankBank07Verified252
import FlankBank07Verified253
import FlankBank07Verified254
import FlankBank07Verified255
import FlankBank07Verified256
import FlankBank07Verified257
import FlankBank07Verified258
import FlankBank07Verified259
import FlankBank07Verified260
import FlankBank07Verified261
import FlankBank07Verified262
import FlankBank07Verified263

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OdaniUnimodal.Replay

def FlankBank07CoverPart10 : List Cell :=
    [⟨382156800, 382361600, 4331583071, 4331653157, 2⟩,
    ⟨382361600, 382566400, 4331564431, 4331634481, 2⟩,
    ⟨382566400, 382976000, 4331489795, 4331653207, 2⟩,
    ⟨382976000, 383385600, 4331452678, 4331615898, 2⟩,
    ⟨383385600, 383590400, 4331471488, 4331541359, 2⟩,
    ⟨383590400, 383795200, 4331452950, 4331522785, 2⟩,
    ⟨383795200, 384204800, 4331378648, 4331541486, 2⟩,
    ⟨384204800, 384614400, 4331341734, 4331504382, 2⟩,
    ⟨384614400, 384716800, 4331379968, 4331419955, 2⟩,
    ⟨384716800, 384819200, 4331370741, 4331410720, 2⟩,
    ⟨384819200, 385024000, 4331342081, 4331411703, 2⟩,
    ⟨385024000, 385228800, 4331323662, 4331393248, 2⟩,
    ⟨385228800, 385433600, 4331305260, 4331374810, 2⟩,
    ⟨385433600, 385638400, 4331286875, 4331356389, 2⟩,
    ⟨385638400, 385843200, 4331268506, 4331337985, 2⟩,
    ⟨385843200, 386252800, 4331194752, 4331356643, 2⟩,
    ⟨386252800, 386457600, 4331213500, 4331282874, 2⟩,
    ⟨386457600, 386662400, 4331195198, 4331264537, 2⟩,
    ⟨386662400, 387072000, 4331121662, 4331283178, 2⟩,
    ⟨387072000, 387481600, 4331085217, 4331246545, 2⟩,
    ⟨387481600, 387891200, 4331048838, 4331209979, 2⟩,
    ⟨387891200, 388096000, 4331067551, 4331136645, 2⟩,
    ⟨388096000, 388300800, 4331049382, 4331118441, 2⟩,
    ⟨388300800, 389120000, 4330800161, 4331276873, 2⟩]

theorem FlankBank07CoverPart10_accepted {c : Cell} (hc : c ∈ FlankBank07CoverPart10) : AcceptedCell c := by
  simp only [FlankBank07CoverPart10, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, FlankBank07Replay240.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay241.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay242.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay243.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay244.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay245.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay246.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay247.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay248.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay249.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay250.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay251.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay252.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay253.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay254.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay255.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay256.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay257.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay258.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay259.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay260.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay261.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay262.cell_ok⟩
  · exact ⟨_, _, _, _, FlankBank07Replay263.cell_ok⟩

end OdaniUnimodal.Replay
