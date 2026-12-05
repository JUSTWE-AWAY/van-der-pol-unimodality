import AmplitudeSign
import CompactGrid
import PhysicalAssembly
import Mathlib.Tactic.Positivity

set_option Elab.async false

namespace VdPUnimodality

open Set OdaniUnimodal.Replay
open scoped ContDiff

noncomputable section

def FlanksAccepted : Prop :=
  ∀ c ∈ compactGrid, c.mode ≠ 1 → AcceptedCell c

private theorem transition_slice :
    compactGrid.filter (fun c => decide (c.mode=1)) = transitionCells := by
  decide +kernel

private theorem compact_accepted (hf : FlanksAccepted) {c : Cell} (hc : c ∈ compactGrid) :
    AcceptedCell c := by
  by_cases h : c.mode=1
  · apply transition_accepts
    rw [← transition_slice]
    exact List.mem_filter.mpr ⟨hc,by simp [h]⟩
  · exact hf c hc h

private theorem mu_full {m : ℝ} (hm : m ∈ Icc (1/4 : ℝ) 20) :
    m ∈ Icc (muTick 5242880) (muTick 419430400) := by
  convert hm using 1
  norm_num [muTick,M]

private theorem mu_tick_bounds {m : ℝ} {l r : ℤ} (hm : m ∈ Icc (muTick l) (muTick r)) :
    (l:ℝ) ≤ m*(M:ℝ) ∧ m*(M:ℝ) ≤ (r:ℝ) := by
  have hM : 0 < (M:ℝ) := by norm_num [M]
  exact ⟨(div_le_iff₀ hM).mp hm.1,(le_div_iff₀ hM).mp hm.2⟩

private theorem mu_tick_mem {m : ℝ} {l r : ℤ} (hl : (l:ℝ) ≤ m*(M:ℝ)) (hr : m*(M:ℝ) ≤ (r:ℝ)) :
    m ∈ Icc (muTick l) (muTick r) := by
  have hM : 0 < (M:ℝ) := by norm_num [M]
  exact ⟨(div_le_iff₀ hM).mpr hl,(le_div_iff₀ hM).mpr hr⟩

private theorem inc_cover {m : ℝ} (hm : m ∈ Icc (1/4 : ℝ) (16/5)) :
    ∃ c ∈ compactGrid, c.mode=0 ∧ m ∈ Icc (muTick c.lo) (muTick c.hi) := by
  have hw := (show coverPass 5242880 419430400 67108864 71303168 compactGrid = true
    from compactGrid_ok)
  simp only [coverPass,Bool.and_eq_true,decide_eq_true_eq] at hw
  have hB : m ∈ Icc (muTick 5242880) (muTick 67108864) := by
    convert hm using 1
    norm_num [muTick,M]
  obtain ⟨hl,hr⟩ := mu_tick_bounds hB
  have hlt : m*(M:ℝ) < (419430400:ℝ) := hr.trans_lt (by norm_num)
  rcases lt_or_eq_of_le hl with hx | hx
  · obtain ⟨c,hc,hL,hR,hmo⟩ := coverWalk_backward hw.2 hx hlt.le
    have hloc : c.lo < 67108864 := by exact_mod_cast hL.trans_le hr
    exact ⟨c,hc,mode_before (by decide) hmo hloc,mu_tick_mem hL.le hR⟩
  · obtain ⟨c,hc,hL,hR,hmo⟩ := coverWalk_forward hw.2 hl hlt
    have hloc : (c.lo:ℝ) < (67108864:ℝ) :=
      hL.trans_lt (hx ▸ (by norm_num : (5242880:ℝ) < 67108864))
    exact ⟨c,hc,mode_before (by decide) hmo (by exact_mod_cast hloc),mu_tick_mem hL hR.le⟩

private theorem dec_cover {m : ℝ} (hm : m ∈ Icc (17/5 : ℝ) 20) :
    ∃ c ∈ compactGrid, c.mode=2 ∧ m ∈ Icc (muTick c.lo) (muTick c.hi) := by
  have hw := (show coverPass 5242880 419430400 67108864 71303168 compactGrid = true
    from compactGrid_ok)
  simp only [coverPass,Bool.and_eq_true,decide_eq_true_eq] at hw
  have hB : m ∈ Icc (muTick 71303168) (muTick 419430400) := by
    convert hm using 1
    norm_num [muTick,M]
  obtain ⟨hl,hr⟩ := mu_tick_bounds hB
  have hlt : (5242880:ℝ) < m*(M:ℝ) := (by norm_num : (5242880:ℝ) < 71303168).trans_le hl
  rcases lt_or_eq_of_le hr with hx | hx
  · obtain ⟨c,hc,hL,hR,hmo⟩ := coverWalk_forward hw.2 hlt.le hx
    have hloc : 71303168 < c.hi := by exact_mod_cast hl.trans_lt hR
    exact ⟨c,hc,mode_after (by decide) hmo hloc,mu_tick_mem hL hR.le⟩
  · obtain ⟨c,hc,hL,hR,hmo⟩ := coverWalk_backward hw.2 hlt hr
    have hpos : (71303168:ℝ) < m*(M:ℝ) := by rw [hx]; norm_num
    have hloc : (71303168:ℝ) < (c.hi:ℝ) :=
      hpos.trans_le hR
    exact ⟨c,hc,mode_after (by decide) hmo (by exact_mod_cast hloc),mu_tick_mem hL.le hR⟩

namespace SmoothNormalizedFamily

theorem compact_bracket (N : SmoothNormalizedFamily) (hf : FlanksAccepted) {m : ℝ}
    (hm : m ∈ Icc (1/4 : ℝ) 20) :
    ∃ l r, Real.sqrt 3 < l ∧ l < r ∧ N.G (m,l)<0 ∧ 0<N.G (m,r) := by
  obtain ⟨c,hc,hμ,_⟩ := coverPass_real_closed compactGrid_ok (mu_full hm)
  have hs := acceptedCell_consequences N.certifiedFamily (compact_accepted hf hc)
  have hh := acceptedCell_finish (compact_accepted hf hc)
  have hv : 0 < c.lo ∧ c.lo < c.hi ∧ 3*X < c.betaLo ∧ c.betaLo < c.betaHi ∧ c.mode ≤ 2 :=
    of_decide_eq_true hh.1
  have hb : betaTick c.betaLo < betaTick c.betaHi :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr hv.2.2.2.1) (by norm_num [X])
  obtain ⟨hl,hr⟩ := hs.bracket m hμ
  rw [N.mismatch_eq hs.lowerDomain] at hl
  rw [N.mismatch_eq hs.upperDomain] at hr
  refine ⟨_,_,Real.sqrt_lt_sqrt (by norm_num) hs.lowerDomain,?_,hl,hr⟩
  exact Real.sqrt_lt_sqrt ((by norm_num : (0:ℝ) ≤ 3).trans hs.lowerDomain.le) hb

private theorem cell_signs (N : SmoothNormalizedFamily) {c : Cell} {m a : ℝ}
    (hc : AcceptedCell c) (hm : m ∈ Icc (muTick c.lo) (muTick c.hi)) (hμ : 0 < m)
    (ha : Real.sqrt 3 < a) (hr : N.G (m,a)=0) :
    (c.mode=0 → paramPartial N.G (m,a)<0) ∧ (c.mode=2 → 0<paramPartial N.G (m,a)) := by
  have ha0 : 0<a := (Real.sqrt_nonneg 3).trans_lt ha
  have hβ := (sq_lt_sq₀ (Real.sqrt_nonneg 3) ha0.le).2 ha
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hβ
  have hs : Real.sqrt (a^2)=a := Real.sqrt_sq ha0.le
  have hh : N.certifiedFamily.mismatch (a^2) hβ m = 0 := by rw [N.mismatch_eq hβ,hs,hr]
  have h := (acceptedCell_consequences N.certifiedFamily hc).root_signs
    (N.beta_mismatch_strict hμ) hm hβ hh
  rw [N.first_eq_partial hβ,hs] at h
  exact ⟨h.1,h.2.2⟩

theorem compact_increase (N : SmoothNormalizedFamily) (hf : FlanksAccepted)
    {m a : ℝ} (hm : m ∈ Icc (1/4 : ℝ) (16/5)) (ha : Real.sqrt 3 < a) (hr : N.G (m,a)=0) :
    paramPartial N.G (m,a)<0 := by
  obtain ⟨c,hc,hcm,hμ⟩ := inc_cover hm
  exact (N.cell_signs (compact_accepted hf hc) hμ ((by norm_num : (0:ℝ) < 1/4).trans_le hm.1) ha hr).1 hcm

theorem compact_decrease (N : SmoothNormalizedFamily) (hf : FlanksAccepted)
    {m a : ℝ} (hm : m ∈ Icc (17/5 : ℝ) 20) (ha : Real.sqrt 3 < a) (hr : N.G (m,a)=0) :
    0<paramPartial N.G (m,a) := by
  obtain ⟨c,hc,hcm,hμ⟩ := dec_cover hm
  exact (N.cell_signs (compact_accepted hf hc) hμ ((by norm_num : (0:ℝ) < 17/5).trans_le hm.1) ha hr).2 hcm

theorem first_total (N : SmoothNormalizedFamily) {m a : ℝ} (ha : Real.sqrt 3 < a) :
    HasFDerivAt (paramPartial N.G)
      (partials (paramPartial (paramPartial N.G) (m,a)) (ampPartial (paramPartial N.G) (m,a))) (m,a) := by
  have h : ContDiffAt ℝ 1 (paramPartial N.G) (m,a) :=
    ((N.smooth_G ha).fderiv_right (m:=1) (by simp)).clm_apply contDiffAt_const
  rw [← fderiv_partials]
  exact (h.differentiableAt one_ne_zero).hasFDerivAt

/-- The remaining inputs are positive jointly smooth shoots, both compact
flank replays, the weak end estimates, and the strong end bracket and
spatial identification. The transition estimates are concrete Lean
certificates. No real sign hypothesis is required on the compact range. -/
theorem physicalAmplitude_strictUnimodality_of_family (N : SmoothNormalizedFamily)
    (hf : FlanksAccepted)
    (hwb : ∀ m ∈ Ioc (0:ℝ) (1/4),
      ∃ l r, Real.sqrt 3 < l ∧ l < r ∧ N.G (m,l)<0 ∧ 0<N.G (m,r))
    (hweak : ∀ m ∈ Ioc (0:ℝ) (1/4), ∀ a > Real.sqrt 3,
      N.G (m,a)=0 → paramPartial N.G (m,a)<0)
    (hsb : ∀ m ≥ 20,
      ∃ l r, Real.sqrt 3 < l ∧ l < r ∧ N.G (m,l)<0 ∧ 0<N.G (m,r))
    (hs : ∀ m ≥ 20, ∀ a > Real.sqrt 3, N.G (m,a)=0 → Nonempty (StrongIdentification N.G m a)) :
    ∃ A : ℝ → ℝ,
      (∀ m > 0, IsVdpAmplitude m (A m)) ∧
      ∃ peak ∈ Ioo (16/5 : ℝ) (17/5), deriv A peak=0 ∧
        StrictMonoOn A (Ioc 0 peak) ∧ StrictAntiOn A (Ici peak) ∧
        IsPositivePeak A peak ∧ (∀ ν, IsPositivePeak A ν → ν=peak) := by
  refine physicalAmplitude_strictUnimodality_of_certified_shoots
    (fun _ _ _ ha => N.strict_total ha)
    (fun _ hm _ ha => N.amplitude_partial_positive hm ha)
    (fun _ _ _ ha => N.first_total ha)
    ?_ (fun m _ a ha => ⟨N.orbitShoot m a ha,N.orbitShoot (-m) a ha,rfl⟩)
    hweak (fun _ hm _ ha hr => N.compact_increase hf hm ha hr)
    (fun _ hm _ ha hr _ => N.peak_curvature hm ha hr)
    (fun _ hm _ ha hr => N.compact_decrease hf hm ha hr) hs
  intro m hm
  by_cases h : m ≤ 1/4
  · exact hwb m ⟨hm,h⟩
  by_cases ht : m ≤ 20
  · exact N.compact_bracket hf ⟨le_of_not_ge h,ht⟩
  · exact hsb m (le_of_not_ge ht)

end SmoothNormalizedFamily

#print axioms SmoothNormalizedFamily.compact_bracket
#print axioms SmoothNormalizedFamily.physicalAmplitude_strictUnimodality_of_family

end

end VdPUnimodality
