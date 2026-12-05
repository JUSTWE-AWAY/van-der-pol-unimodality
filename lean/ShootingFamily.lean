import TurnEquation
import NormalizedOrbit
import VariationProfiles
import PeakCertificateSound
import AmplitudePartial
import ShootingImplicit

set_option Elab.async false

namespace VdPUnimodality

open Filter Set OdaniUnimodal.Replay
open scoped Topology ContDiff

noncomputable section

/-- Positive normalized shoots across the section. The coordinates are
physical damping, amplitude, and normalized position time. -/
structure SmoothNormalizedFamily where
  speed : TurnInput → ℝ
  smooth : ∀ (m a : ℝ), Real.sqrt 3 < a → ∀ t ∈ Icc (0:ℝ) 1,
    ContDiffAt ℝ ω speed ((m,a),t)
  positive : ∀ (m a : ℝ), Real.sqrt 3 < a → ∀ t ∈ Icc (0:ℝ) 1, 0 < speed ((m,a),t)
  turn : ∀ (m a : ℝ), Real.sqrt 3 < a → speed ((m,a),0) = Real.sqrt 2
  equation : ∀ (m a : ℝ), Real.sqrt 3 < a → ∀ t ∈ Icc (0:ℝ) 1,
    t*timeSlope speed ((m,a),t)+speed ((m,a),t) =
      2*(1-t^2)/speed ((m,a),t) - 2*m*(a^2*(1-t^2)^2-1)*t

namespace SmoothNormalizedFamily

def orbitShoot (N : SmoothNormalizedFamily) (m a : ℝ) (ha : Real.sqrt 3 < a) :
    NormalizedShoot m a where
  u t := N.speed ((m,a),t)
  du t := timeSlope N.speed ((m,a),t)
  positive := N.positive m a ha
  deriv t ht := (timeSlice_derivative ((N.smooth m a ha t ht).differentiableAt (by simp))).hasDerivWithinAt
  equation := N.equation m a ha

def dampingSlice (N : SmoothNormalizedFamily) (a σ : ℝ) (p : Coordinates) : ℝ :=
  N.speed ((-σ*p.2,a),p.1)

def amplitudeSlice (N : SmoothNormalizedFamily) (m σ : ℝ) (p : Coordinates) : ℝ :=
  N.speed ((-σ*m,p.2),p.1)

theorem dampingSlice_smooth (N : SmoothNormalizedFamily) {t μ a σ : ℝ}
    (ha : Real.sqrt 3 < a) (ht : t ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ ω (N.dampingSlice a σ) (t,μ) := by
  unfold dampingSlice
  exact (N.smooth (-σ*μ) a ha t ht).comp (t,μ) (by fun_prop)

theorem amplitudeSlice_smooth (N : SmoothNormalizedFamily) {t μ a σ : ℝ}
    (ha : Real.sqrt 3 < a) (ht : t ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ ω (N.amplitudeSlice μ σ) (t,a) := by
  unfold amplitudeSlice
  exact (N.smooth (-σ*μ) a ha t ht).comp (t,a) (by fun_prop)

private theorem time_drift {μ a u d t : ℝ} (ht : t ≠ 0)
    (hd : t*d+u = 2*(1-t^2)/u - 2*μ*(a^2*(1-t^2)^2-1)*t) :
    d = shootDrift t u - 2*μ*(a^2*(1-t^2)^2-1) := by
  unfold shootDrift
  apply (eq_sub_iff_add_eq).mpr
  apply (eq_div_iff ht).mpr
  linear_combination hd

theorem dampingSlice_equation (N : SmoothNormalizedFamily) {t μ a σ : ℝ}
    (ha : Real.sqrt 3 < a) (ht : t ∈ Ioo (0:ℝ) 1) :
    dtime (N.dampingSlice a σ) (t,μ) =
      shootDrift t (N.dampingSlice a σ (t,μ)) + μ*firstForcing (a^2) σ t := by
  have ht' := Ioo_subset_Icc_self ht
  have h := (time_hasDerivAt ((N.dampingSlice_smooth ha ht' (μ:=μ) (σ:=σ)).differentiableAt
    (by simp))).unique (timeSlice_derivative ((N.smooth (-σ*μ) a ha t ht').differentiableAt (by simp)))
  rw [h]
  unfold dampingSlice
  rw [time_drift ht.1.ne' (N.equation (-σ*μ) a ha t ht')]
  unfold firstForcing
  ring

theorem amplitudeSlice_equation (N : SmoothNormalizedFamily) {t μ a σ : ℝ}
    (ha : Real.sqrt 3 < a) (ht : t ∈ Ioo (0:ℝ) 1) :
    dtime (N.amplitudeSlice μ σ) (t,a) =
      shootDrift t (N.amplitudeSlice μ σ (t,a)) + μ*firstForcing (a^2) σ t := by
  have ht' := Ioo_subset_Icc_self ht
  have h := (time_hasDerivAt ((N.amplitudeSlice_smooth ha ht' (μ:=μ) (σ:=σ)).differentiableAt
    (by simp))).unique (timeSlice_derivative ((N.smooth (-σ*μ) a ha t ht').differentiableAt (by simp)))
  rw [h]
  unfold amplitudeSlice
  rw [time_drift ht.1.ne' (N.equation (-σ*μ) a ha t ht')]
  unfold firstForcing
  ring

def dampingRow (N : SmoothNormalizedFamily) (β : ℝ) (σ : ℝ) (hβ : 3 < β) :
    DampingRow β σ := by
  have ha := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 3) hβ
  have hb := Real.sq_sqrt (by linarith : 0 ≤ β)
  refine ⟨N.dampingSlice (Real.sqrt β) σ, ?_, ?_, ?_, ?_⟩
  · intro t ht μ
    exact (N.dampingSlice_smooth ha ht (μ:=μ)).of_le (by simp)
  · exact fun t ht μ => N.positive (-σ*μ) (Real.sqrt β) ha t ht
  · exact fun m => N.turn (-σ*m) (Real.sqrt β) ha
  · intro t ht μ
    have he := N.dampingSlice_equation (μ:=μ) (σ:=σ) ha ht
    rwa [hb] at he

def certifiedFamily (N : SmoothNormalizedFamily) : ShootFamily where
  profile β μ σ hb := (N.dampingRow β σ hb).profile μ
  firstDerivative β hb μ := by
    let q := N.dampingRow β ((1:ℤ):ℝ) hb
    let p := N.dampingRow β ((-1:ℤ):ℝ) hb
    have hq := parameter_hasDerivAt ((q.smooth 1 (by norm_num) μ).differentiableAt (by norm_num))
    have hp := parameter_hasDerivAt ((p.smooth 1 (by norm_num) μ).differentiableAt (by norm_num))
    simp only [DampingRow.profile_speed,DampingRow.profile_first]
    exact hq.fun_sub hp

def G (N : SmoothNormalizedFamily) (p : ℝ × ℝ) : ℝ :=
  N.speed ((-p.1,p.2),1)-N.speed ((p.1,p.2),1)

theorem smooth_G (N : SmoothNormalizedFamily) {m a : ℝ} (ha : Real.sqrt 3 < a) :
    ContDiffAt ℝ ω N.G (m,a) := by
  unfold G
  have hplus := (N.smooth (-m) a ha 1 (by norm_num)).comp (m,a)
    (show ContDiffAt ℝ ω (fun p : ℝ×ℝ => ((-p.1,p.2),(1:ℝ))) (m,a) from by fun_prop)
  have hminus := (N.smooth m a ha 1 (by norm_num)).comp (m,a)
    (show ContDiffAt ℝ ω (fun p : ℝ×ℝ => ((p.1,p.2),(1:ℝ))) (m,a) from by fun_prop)
  exact hplus.sub hminus

def paramPartial (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (1,0)
def ampPartial (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (0,1)

theorem fderiv_partials (F : ℝ×ℝ→ℝ) (x : ℝ×ℝ) :
    fderiv ℝ F x = partials (paramPartial F x) (ampPartial F x) := by
  apply ContinuousLinearMap.ext
  intro p
  rw [partials_apply]
  change fderiv ℝ F x p = fderiv ℝ F x (1,0)*p.1+fderiv ℝ F x (0,1)*p.2
  conv_lhs => rw [show p = p.1 • ((1,0):ℝ×ℝ) + p.2 • ((0,1):ℝ×ℝ) by ext <;> simp]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

theorem strict_total (N : SmoothNormalizedFamily) {m a : ℝ} (ha : Real.sqrt 3 < a) :
    HasStrictFDerivAt N.G (partials (paramPartial N.G (m,a)) (ampPartial N.G (m,a))) (m,a) := by
  rw [← fderiv_partials]
  exact (N.smooth_G ha).hasStrictFDerivAt_fderiv (by simp)

theorem mismatch_eq (N : SmoothNormalizedFamily) {β : ℝ} (hb : 3 < β) (μ : ℝ) :
    N.certifiedFamily.mismatch β hb μ = N.G (μ,Real.sqrt β) := by
  simp [ShootFamily.mismatch,certifiedFamily,DampingRow.profile_speed,dampingRow,dampingSlice,G]

theorem first_eq_partial (N : SmoothNormalizedFamily) {β : ℝ} (hb : 3 < β) (μ : ℝ) :
    N.certifiedFamily.first β hb μ = paramPartial N.G (μ,Real.sqrt β) := by
  have h := N.certifiedFamily.firstDerivative β hb μ
  change HasDerivAt (N.certifiedFamily.mismatch β hb) (N.certifiedFamily.first β hb μ) μ at h
  have hs : N.certifiedFamily.mismatch β hb = fun m => N.G (m,Real.sqrt β) :=
    funext (N.mismatch_eq hb)
  rw [hs] at h
  exact h.unique (time_hasDerivAt
    ((N.smooth_G (m:=μ) (Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 3) hb)).differentiableAt (by simp)))

theorem second_eq_partial (N : SmoothNormalizedFamily) {β : ℝ} (hb : 3 < β) (μ : ℝ) :
    N.certifiedFamily.second β hb μ = paramPartial (paramPartial N.G) (μ,Real.sqrt β) := by
  let q := N.dampingRow β ((1:ℤ):ℝ) hb
  let p := N.dampingRow β ((-1:ℤ):ℝ) hb
  have hq := parameter_hasDerivAt ((dparameter_contDiffAt (n:=3)
    (q.smooth 1 (by norm_num) μ)).differentiableAt (by norm_num))
  have hp := parameter_hasDerivAt ((dparameter_contDiffAt (n:=3)
    (p.smooth 1 (by norm_num) μ)).differentiableAt (by norm_num))
  have h : HasDerivAt (N.certifiedFamily.first β hb) (N.certifiedFamily.second β hb μ) μ := by
    change HasDerivAt (fun m => N.certifiedFamily.first β hb m) (N.certifiedFamily.second β hb μ) μ
    simp only [ShootFamily.first,ShootFamily.second,certifiedFamily,
      DampingRow.profile_first,DampingRow.profile_second]
    exact hq.fun_sub hp
  have hv : N.certifiedFamily.first β hb = fun m => paramPartial N.G (m,Real.sqrt β) :=
    funext (N.first_eq_partial hb)
  rw [hv] at h
  have hs := N.smooth_G (m:=μ) (Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 3) hb)
  have ht : ContDiffAt ℝ 1 (paramPartial N.G) (μ,Real.sqrt β) :=
    (hs.fderiv_right (m:=1) (by simp)).clm_apply contDiffAt_const
  exact h.unique (time_hasDerivAt (ht.differentiableAt one_ne_zero))

end SmoothNormalizedFamily

#print axioms SmoothNormalizedFamily.certifiedFamily
#print axioms SmoothNormalizedFamily.strict_total
#print axioms SmoothNormalizedFamily.first_eq_partial
#print axioms SmoothNormalizedFamily.second_eq_partial

end

end VdPUnimodality
