import WeakCandidateComparison
import UnimodalityFromReplay

set_option Elab.async false

namespace VdPUnimodality

open Set UnimodalityWeak SmoothNormalizedFamily

noncomputable section

def quarterBudget : WeakErrorBudget where
  speedLower := 923/1000
  denomLower := 922/1000
  firstMax := 777/1000
  secondMax := 298/1000
  thirdMax := 188/1000
  speedError := 53/10000000
  firstError := 5/100000
  secondError := 54/100000
  thirdError := 19/2000
  speedLower_pos := by norm_num
  denomLower_pos := by norm_num
  speedError_nonneg := by norm_num
  firstError_nonneg := by norm_num
  secondError_nonneg := by norm_num
  thirdError_nonneg := by norm_num
  denominator_transfer := by norm_num
  bound0 := by norm_num [d0Max]
  bound1 := by norm_num [d1Max]
  bound2 := by norm_num [d2Max]
  bound3 := by norm_num [d3Max]

def SmoothNormalizedFamily.QuarterThirdBound (N : SmoothNormalizedFamily) : Prop :=
  ∀ a ∈ Icc (2:ℝ) aUpper, ∀ m ∈ Ioo (0:ℝ) (1/4),
    -(4/25:ℝ) ≤ N.K (m,a) ∧ N.K (m,a) ≤ -(1/20:ℝ)

private theorem sqrt3_lt_two : Real.sqrt 3 < (2:ℝ) := by
  apply (sq_lt_sq₀ (Real.sqrt_nonneg 3) (by norm_num)).mp
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

private theorem jet_quarter (N : SmoothNormalizedFamily) {a : ℝ} (ha : Real.sqrt 3<a) :
    Jet3 (1/4:ℝ) (fun m => N.G (m,a)) (fun m => paramPartial N.G (m,a))
      (fun m => N.J (m,a)) (fun m => N.K (m,a)) where
  cont0 t _ := (N.g_parameter_deriv ha (μ:=t)).continuousAt.continuousWithinAt
  cont1 t _ := (N.first_parameter_deriv ha (μ:=t)).continuousAt.continuousWithinAt
  cont2 t _ := (N.second_parameter_deriv ha (μ:=t)).continuousAt.continuousWithinAt
  deriv0 _ _ := N.g_parameter_deriv ha
  deriv1 _ _ := N.first_parameter_deriv ha
  deriv2 _ _ := N.second_parameter_deriv ha

theorem weak_quarter_brackets (N : SmoothNormalizedFamily) (h : N.QuarterThirdBound)
    {m : ℝ} (hm : m ∈ Ioc (0:ℝ) (1/4)) :
    N.G (m,2)<0 ∧ 0<N.G (m,aUpper) := by
  have h2a : (2:ℝ) < aUpper := by norm_num [aUpper]
  have hUa := sqrt3_lt_two.trans h2a
  have hz (a : ℝ) : N.G (0,a)=0 := by simp [SmoothNormalizedFamily.G]
  constructor
  · exact lower_amplitude_bracket (f:=fun x => N.G (x,2)) (C:= -(1/20:ℝ))
      (jet_quarter N sqrt3_lt_two) (hz 2)
      ((N.harmonic_initial_slope (a:=2) le_rfl).2 rfl)
      (N.second_parameter_zero sqrt3_lt_two) (by norm_num)
      (fun t ht => (h 2 ⟨le_rfl,h2a.le⟩ t ht).2) hm
  · exact upper_amplitude_bracket (f:=fun x => N.G (x,aUpper))
      (L:= -(4/25:ℝ)) (d:=(aUpper^2-4)/3)
      (jet_quarter N hUa) (hz aUpper) (N.second_parameter_zero hUa)
      (by norm_num) (N.harmonic_initial_slope h2a.le).1 (by norm_num [aUpper])
      (fun t ht => (h aUpper ⟨h2a.le,le_rfl⟩ t ht).1) hm

theorem weak_quarter_sign (N : SmoothNormalizedFamily) (h : N.QuarterThirdBound)
    {m a : ℝ} (hm : m ∈ Ioc (0:ℝ) (1/4)) (ha : Real.sqrt 3<a) (hrt : N.G (m,a)=0) :
    paramPartial N.G (m,a)<0 := by
  obtain ⟨hl,hr⟩ := weak_quarter_brackets N h hm
  have h2a : (2:ℝ)<aUpper := by norm_num [aUpper]
  have hbox : a∈Icc (2:ℝ) aUpper := by
    constructor
    · by_contra! hn
      have hc : N.G (m,a)<N.G (m,2) := N.mismatch_strict hm.1 ha sqrt3_lt_two hn
      rw [hrt] at hc
      exact hl.not_gt hc
    · by_contra! hn
      have hc : N.G (m,aUpper)<N.G (m,a) := N.mismatch_strict hm.1 (sqrt3_lt_two.trans h2a) ha hn
      rw [hrt] at hc
      exact hr.not_gt hc
  exact root_derivative_negative (f:=fun x => N.G (x,a)) (C:= -(1/20:ℝ)) (jet_quarter N ha)
    (by simp [SmoothNormalizedFamily.G]) (N.second_parameter_zero ha) (by norm_num)
    (fun t ht => (h a hbox t ht).2) hm hrt

theorem physicalAmplitude_strictUnimodality_from_quarter
    (hf : FlanksAccepted) (hw : canonicalFamily.QuarterThirdBound) :
    ∃ A : ℝ → ℝ, (∀ m > 0, IsVdpAmplitude m (A m)) ∧
      ∃ peak ∈ Ioo (16/5 : ℝ) (17/5), deriv A peak=0 ∧
        StrictMonoOn A (Ioc 0 peak) ∧ StrictAntiOn A (Ici peak) ∧
        IsPositivePeak A peak ∧ (∀ ν, IsPositivePeak A ν → ν=peak) :=
  physicalAmplitude_strictUnimodality_from_end_signs canonicalFamily hf
    (fun _ hm => weak_quarter_brackets canonicalFamily hw hm)
    (fun _ hm _ ha hr => weak_quarter_sign canonicalFamily hw hm ha hr)
    (strong_end_brackets canonicalFamily)

#print axioms quarterBudget
#print axioms physicalAmplitude_strictUnimodality_from_quarter

end

end VdPUnimodality
