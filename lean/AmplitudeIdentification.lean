import WeakQuarterCertificate

namespace VdPUnimodality

open Filter Set
open scoped Topology

/-- Nonconstant periodic solutions at fixed damping trace the same phase-space orbit. -/
def VdpPeriodicOrbitsUnique (m : ℝ) : Prop :=
  ∀ γ δ : ℝ → ℝ × ℝ,
    IsIntegralCurve γ (fun _ => vdpField m) →
    IsIntegralCurve δ (fun _ => vdpField m) →
    (∃ T > 0, Function.Periodic γ T) → (∃ T > 0, Function.Periodic δ T) →
    (∃ s t, γ s ≠ γ t) → (∃ s t, δ s ≠ δ t) → range γ = range δ

theorem vdpAmplitude_eq_of_unique_periodic_orbit {m a b : ℝ}
    (hunique : VdpPeriodicOrbitsUnique m) (ha : IsVdpAmplitude m a)
    (hb : IsVdpAmplitude m b) : a = b := by
  obtain ⟨γ, T, hT, hγ, hperiodγ, hnonconstantγ, hstartγ, hboundγ⟩ := ha
  obtain ⟨δ, U, hU, hδ, hperiodδ, hnonconstantδ, hstartδ, hboundδ⟩ := hb
  have horbit := hunique γ δ hγ hδ ⟨T, hT, hperiodγ⟩ ⟨U, hU, hperiodδ⟩
    hnonconstantγ hnonconstantδ
  apply le_antisymm
  · have hmem : (a, (0 : ℝ)) ∈ range δ := by
      rw [← horbit]
      exact ⟨0, hstartγ⟩
    obtain ⟨t, ht⟩ := hmem
    exact (congrArg Prod.fst ht).symm.le.trans (hboundδ t)
  · have hmem : (b, (0 : ℝ)) ∈ range γ := by
      rw [horbit]
      exact ⟨0, hstartδ⟩
    obtain ⟨t, ht⟩ := hmem
    exact (congrArg Prod.fst ht).symm.le.trans (hboundγ t)

#print axioms vdpAmplitude_eq_of_unique_periodic_orbit

/-- Transfer the result to a prescribed amplitude function whenever the
amplitude of every physical periodic orbit agrees with that function. -/
theorem identifiedAmplitude_strictUnimodality_from_flanks (hf : FlanksAccepted)
    (A : ℝ → ℝ) (identity : ∀ m>0, ∀ a, IsVdpAmplitude m a → a=A m) :
    ∃ peak ∈ Ioo (16/5 : ℝ) (17/5), deriv A peak=0 ∧
      StrictMonoOn A (Ioc 0 peak) ∧ StrictAntiOn A (Ici peak) ∧
      IsPositivePeak A peak ∧ (∀ ν, IsPositivePeak A ν → ν=peak) := by
  obtain ⟨B,hB,p,hp,hder,hinc,hdec,hpeak,_⟩ := physicalAmplitude_strictUnimodality_from_flanks hf
  have hpos := hpeak.1
  have heq (m : ℝ) (hm : 0<m) : B m=A m := identity m hm (B m) (hB m hm)
  have hev : B=ᶠ[𝓝 p] A := eventually_of_mem (Ioi_mem_nhds hpos) heq
  have hi : StrictMonoOn A (Ioc 0 p) := by
    intro x hx y hy h
    rw [← heq x hx.1,← heq y hy.1]
    exact hinc hx hy h
  have hd : StrictAntiOn A (Ici p) := by
    intro x hx y hy h
    rw [← heq x (hpos.trans_le hx),← heq y (hpos.trans_le hy)]
    exact hdec hx hy h
  have hApeak : IsPositivePeak A p :=
    ⟨hpos,hi.mono fun _ h => ⟨h.1,h.2.le⟩,hd.mono Ioi_subset_Ici_self⟩
  exact ⟨p,hp,hev.deriv_eq.symm.trans hder,hi,hd,hApeak,
    fun _ hp' => positivePeak_unique hp' hApeak⟩

#print axioms identifiedAmplitude_strictUnimodality_from_flanks

end VdPUnimodality
