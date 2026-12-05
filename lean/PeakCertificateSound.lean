module

public import CompactCertificate
public import TransitionCover

@[expose] public section

namespace OdaniUnimodal.Replay

open Set

theorem transition_accepts {c : Cell} (h : c ∈ transitionCells) : AcceptedCell c := by
  simp only [transitionCells,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,_,_,PeakReplay0.cell_ok⟩
  · exact ⟨_,_,_,_,PeakReplay1.cell_ok⟩
  · exact ⟨_,_,_,_,PeakReplay2.cell_ok⟩
  · exact ⟨_,_,_,_,PeakReplay3.cell_ok⟩
  · exact ⟨_,_,_,_,PeakReplay4.cell_ok⟩
  · exact ⟨_,_,_,_,PeakReplay5.cell_ok⟩
  · exact ⟨_,_,_,_,PeakReplay6.cell_ok⟩
  · exact ⟨_,_,_,_,PeakReplay7.cell_ok⟩

private theorem transition_modes : transitionCells.all (fun c => decide (c.mode=1)) = true := by
  decide +kernel

/-- Over the entire closed transition band, the actual second damping
variation is strictly positive at any mismatch root. All eight concrete
certificate cells are checked by the ordinary Lean kernel. -/
theorem peak_curvature_at_match (F : ShootFamily) {μ β : ℝ}
    (hμ : μ ∈ Icc (16/5 : ℝ) (17/5))
    (hmono : ∀ {a b} (ha : 3 < a) (hb : 3 < b), a < b →
        F.mismatch a ha μ < F.mismatch b hb μ)
    (hb : 3 < β) (hroot : F.mismatch β hb μ = 0) :
    0 < F.second β hb μ := by
  have hL : muTick 67108864 = (16/5 : ℝ) := by norm_num [muTick,M]
  have hR : muTick 71303168 = (17/5 : ℝ) := by norm_num [muTick,M]
  have hmt : μ ∈ Icc (muTick 67108864) (muTick 71303168) := by rwa [hL,hR]
  obtain ⟨c,hc,hμc,_⟩ := coverPass_real_closed transitionCover_ok hmt
  have hcm : c.mode = 1 := of_decide_eq_true (List.all_eq_true.mp transition_modes c hc)
  exact ((acceptedCell_consequences F (transition_accepts hc)).root_signs hmono hμc hb hroot).2.1 hcm

#print axioms transition_accepts
#print axioms peak_curvature_at_match

end OdaniUnimodal.Replay
