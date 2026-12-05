import WeakFamily
import StrongFamily

set_option Elab.async false

namespace VdPUnimodality

open Set

def StrongEndBrackets (N : SmoothNormalizedFamily) : Prop :=
  ∀ m ≥ 20, N.G (m,2) ≤ 0 ∧ 0 < N.G (m,81/40)

private theorem sqrt3_lt_two : Real.sqrt 3 < (2:ℝ) := by
  apply (sq_lt_sq₀ (Real.sqrt_nonneg 3) (by norm_num)).mp
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- Strict unimodality of the physical amplitude follows from four
inputs: existence of a positive analytic shooting family, acceptance
of the two compact flank banks, the real weak third-variation bound, and
the strong-end amplitude brackets. All derivative and peak-area
connections are established inside Lean. -/
theorem physicalAmplitude_strictUnimodality_from_end_signs
    (N : SmoothNormalizedFamily) (hf : FlanksAccepted)
    (hb : ∀ m ∈ Ioc (0:ℝ) (1/4), N.G (m,2)<0 ∧ 0<N.G (m,UnimodalityWeak.aUpper))
    (hd : ∀ m ∈ Ioc (0:ℝ) (1/4), ∀ a, Real.sqrt 3<a →
      N.G (m,a)=0 → SmoothNormalizedFamily.paramPartial N.G (m,a)<0)
    (hs : StrongEndBrackets N) :
    ∃ A : ℝ → ℝ,
      (∀ m > 0, IsVdpAmplitude m (A m)) ∧
      ∃ peak ∈ Ioo (16/5 : ℝ) (17/5), deriv A peak=0 ∧
        StrictMonoOn A (Ioc 0 peak) ∧ StrictAntiOn A (Ici peak) ∧
        IsPositivePeak A peak ∧ (∀ ν, IsPositivePeak A ν → ν=peak) := by
  refine N.physicalAmplitude_strictUnimodality_of_family hf ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hl,hr⟩ := hb m hm
    exact ⟨2,UnimodalityWeak.aUpper,sqrt3_lt_two,by norm_num [UnimodalityWeak.aUpper],hl,hr⟩
  · exact hd
  · intro m hm
    have hμ : 0 < m := (by norm_num : (0:ℝ) < 20).trans_le hm
    let l := (Real.sqrt 3+2)/2
    have hl : Real.sqrt 3 < l := by unfold l; linarith [sqrt3_lt_two]
    have hl2 : l < 2 := by unfold l; linarith [sqrt3_lt_two]
    obtain ⟨hbad,hgood⟩ := hs m hm
    exact ⟨l,81/40,hl,hl2.trans (by norm_num),
      (N.mismatch_strict hμ hl sqrt3_lt_two hl2).trans_le hbad,hgood⟩
  · intro m hm a ha hr
    have hμ : 0 < m := (by norm_num : (0:ℝ) < 20).trans_le hm
    obtain ⟨hbad,hgood⟩ := hs m hm
    have hl : 2 ≤ a := by
      by_contra! h
      have hc : N.G (m,a) < N.G (m,2) := N.mismatch_strict hμ ha sqrt3_lt_two h
      rw [hr] at hc
      exact (not_lt_of_ge hbad) hc
    have hh : a < 81/40 := by
      by_contra! h
      have hu := sqrt3_lt_two.trans (by norm_num : (2:ℝ) < 81/40)
      have hc : N.G (m,81/40) ≤ N.G (m,a) := (N.mismatch_strict hμ).monotoneOn hu ha h
      rw [hr] at hc
      exact (not_lt_of_ge hc) hgood
    exact N.strong_identification ha hm hl hh

theorem physicalAmplitude_strictUnimodality_from_bounds
    (N : SmoothNormalizedFamily) (hf : FlanksAccepted)
    (hw : N.WeakThirdBound) (hs : StrongEndBrackets N) :
    ∃ A : ℝ → ℝ,
      (∀ m > 0, IsVdpAmplitude m (A m)) ∧
      ∃ peak ∈ Ioo (16/5 : ℝ) (17/5), deriv A peak=0 ∧
        StrictMonoOn A (Ioc 0 peak) ∧ StrictAntiOn A (Ici peak) ∧
        IsPositivePeak A peak ∧ (∀ ν, IsPositivePeak A ν → ν=peak) :=
  physicalAmplitude_strictUnimodality_from_end_signs N hf
    (fun _ hm => N.weak_brackets hw hm) (fun _ hm _ ha hr => N.weak_first_negative hw hm ha hr) hs

#print axioms physicalAmplitude_strictUnimodality_from_end_signs
#print axioms physicalAmplitude_strictUnimodality_from_bounds

end VdPUnimodality
