import PeriodicOrbit
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option Elab.async false

namespace VdPUnimodality

open Filter Function Set
open scoped Topology

/-- A positive descending shoot with normalized position `a(1-t²)` and
physical velocity `-at*u(t)`. The nondivided differential identity includes both
endpoints and makes the compatibility at the initial turn explicit. -/
structure NormalizedShoot (μ a : ℝ) where
  u : ℝ → ℝ
  du : ℝ → ℝ
  positive : ∀ t ∈ Icc (0 : ℝ) 1, 0 < u t
  deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (du t) (Icc 0 1) t
  equation : ∀ t ∈ Icc (0 : ℝ) 1,
    t * du t + u t = 2 * (1-t^2) / u t - 2 * μ * (a^2 * (1-t^2)^2 - 1) * t

private theorem NormalizedShoot.continuousOn {μ a : ℝ} (S : NormalizedShoot μ a) :
    ContinuousOn S.u (Icc 0 1) :=
  fun t ht => (S.deriv t ht).continuousWithinAt

noncomputable def NormalizedShoot.shape {μ a : ℝ} (S : NormalizedShoot μ a) (t : ℝ) :
    ℝ × ℝ := (a*(1-t^2), -a*t*S.u t)

private theorem NormalizedShoot.shape_deriv {μ a : ℝ} (S : NormalizedShoot μ a)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt S.shape ((2/S.u t) • vdpField μ (S.shape t)) (Icc 0 1) t := by
  have hT := (hasDerivAt_id t).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  have hX := ((hT.pow 2).const_sub 1).const_mul a
  have hV := (hT.const_mul (-a)).mul (S.deriv t ht)
  convert hX.prodMk hV using 1
  · rfl
  · apply Prod.ext
    · change (2/S.u t)*(-a*t*S.u t) = a * -(↑2 * t^(2-1) * 1)
      norm_num
      field_simp [(S.positive t ht).ne']
    · change (2/S.u t)*(-(a*(1-t^2))-μ*((a*(1-t^2))^2-1)*(-a*t*S.u t)) =
        (-a*1)*S.u t + (-a*t)*S.du t
      have alg : (-a*1)*S.u t + (-a*t)*S.du t = -a*(t*S.du t+S.u t) := by ring
      rw [alg, S.equation t ht]
      field_simp [(S.positive t ht).ne']
      ring

private noncomputable def travelTime (speed : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in 0..t, 2 / speed s

private theorem travelTime_deriv {speed : ℝ → ℝ} (hc : Continuous speed)
    (hp : ∀ t, 0 < speed t) (t : ℝ) :
    HasDerivAt (travelTime speed) (2 / speed t) t := by
  have hf : Continuous (fun s => 2 / speed s) :=
    continuous_const.div hc (fun s => (hp s).ne')
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem travelTime_strictMono {speed : ℝ → ℝ} (hc : Continuous speed)
    (hp : ∀ t, 0 < speed t) : StrictMono (travelTime speed) :=
  strictMono_of_deriv_pos fun t => by
    rw [(travelTime_deriv hc hp t).deriv]
    exact div_pos (by norm_num) (hp t)

private theorem travelTime_surjective {speed : ℝ → ℝ} {B : ℝ} (hc : Continuous speed)
    (hp : ∀ t, 0 < speed t) (hB : 0 < B) (hb : ∀ t, speed t ≤ B) :
    Surjective (travelTime speed) := by
  let c : ℝ := 2/B
  have hc0 : 0<c := by dsimp [c]; positivity
  have hD (t : ℝ) :
      HasDerivAt (fun s => travelTime speed s - c*s) (2/speed t-c) t := by
    have hlin := (hasDerivAt_id t).const_mul c
    simp only [id_eq, mul_one] at hlin
    exact (travelTime_deriv hc hp t).sub hlin
  have hmono : Monotone (fun t => travelTime speed t - c*t) := by
    apply monotone_of_deriv_nonneg (fun t => (hD t).differentiableAt)
    intro t
    rw [(hD t).deriv]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) (hp t) (hb t))
  have h0 : travelTime speed 0 = 0 := by simp [travelTime]
  intro y
  let l := min 0 (y/c)
  let r := max 0 (y/c)
  have hL : l ≤ 0 := min_le_left _ _
  have hR : 0 ≤ r := le_max_left _ _
  have hL' : travelTime speed l ≤ c*l := by
    have h := hmono hL
    simp only [h0, mul_zero, sub_zero] at h
    linarith
  have hR' : c*r ≤ travelTime speed r := by
    have h := hmono hR
    simp only [h0, mul_zero, sub_zero] at h
    linarith
  have hcL : c*l ≤ y := by
    have h := (le_div_iff₀ hc0).mp (min_le_right (0 : ℝ) (y/c))
    simpa [c, l, mul_comm] using h
  have hcR : y ≤ c*r := by
    have h := (div_le_iff₀ hc0).mp (le_max_right (0 : ℝ) (y/c))
    simpa [c, r, mul_comm] using h
  have hcont : Continuous (travelTime speed) :=
    continuous_iff_continuousAt.mpr fun t => (travelTime_deriv hc hp t).continuousAt
  obtain ⟨x, _, hxy⟩ := intermediate_value_Icc (hL.trans hR) hcont.continuousOn
    (show y ∈ Icc (travelTime speed l) (travelTime speed r) from ⟨hL'.trans hcL, hcR.trans hR'⟩)
  exact ⟨x, hxy⟩

/-- The physical clock for the whole positive normalized shoot. -/
theorem NormalizedShoot.exists_physicalClock {μ a : ℝ} (S : NormalizedShoot μ a) :
    ∃ clock : ℝ ≃o ℝ, clock 0=0 ∧
      IsIntegralCurveOn (fun s => S.shape (clock.symm s)) (fun _ => vdpField μ) (Icc 0 (clock 1)) := by
  let clip := projIcc (0 : ℝ) 1 (by norm_num)
  let speed : ℝ → ℝ := fun t => S.u (clip t)
  have hs (t : ℝ) : 0 < speed t := S.positive _ (clip t).2
  have hu : Continuous speed :=
    S.continuousOn.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      (fun t => (clip t).2)
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)) S.continuousOn
  let clock := StrictMono.orderIsoOfSurjective (travelTime speed) (travelTime_strictMono hu hs)
    (travelTime_surjective hu hs (S.positive t ht) (fun y => hmax (clip y).2))
  have hclock0 : clock 0 = 0 := by change travelTime speed 0 = 0; simp [travelTime]
  refine ⟨clock,hclock0,?_⟩
  · intro t ht
    have hclock_mem : MapsTo clock.symm (Icc 0 (clock 1)) (Icc 0 1) := by
      intro x hx
      have h0x : clock 0 ≤ x := by rw [hclock0]; exact hx.1
      have hx1 := clock.symm.monotone h0x
      have hx2 := clock.symm.monotone hx.2
      exact ⟨by simpa using hx1, by simpa using hx2⟩
    have hin := hclock_mem ht
    have hi := HasDerivAt.of_local_left_inverse clock.symm.continuous.continuousAt
      (travelTime_deriv hu hs (clock.symm t)) (div_pos (by norm_num) (hs (clock.symm t))).ne'
      (Eventually.of_forall clock.apply_symm_apply)
    have hd := (S.shape_deriv hin).scomp t hi.hasDerivWithinAt hclock_mem
    have huEq : speed (clock.symm t) = S.u (clock.symm t) := by
      unfold speed clip
      rw [projIcc_of_mem _ hin]
    have hd0 : 2/S.u (clock.symm t) ≠ 0 := (div_pos (by norm_num) (S.positive _ hin)).ne'
    rw [huEq, smul_smul, inv_mul_cancel₀ hd0, one_smul] at hd
    exact hd

/-- A normalized positive shoot supplies an actual trajectory segment of the
van der Pol system via the inverse of its positive time change. -/
theorem NormalizedShoot.exists_physicalArc {μ a : ℝ} (ha : 0 < a)
    (S : NormalizedShoot μ a) :
    ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧
      IsIntegralCurveOn γ (fun _ => vdpField μ) (Icc 0 T) ∧
      γ 0 = (a,0) ∧ γ T = (0,-a*S.u 1) ∧
      ∀ t ∈ Icc 0 T, (γ t).1 ∈ Icc 0 a := by
  obtain ⟨clock,hclock0,hγ⟩ := S.exists_physicalClock
  have hinv0 : clock.symm 0 = 0 := by
    calc
      clock.symm 0 = clock.symm (clock 0) := congrArg clock.symm hclock0.symm
      _ = 0 := clock.symm_apply_apply _
  have hT : 0 < clock 1 := by have h := clock.strictMono (show (0 : ℝ) < 1 by norm_num); rwa [hclock0] at h
  let γ := fun t => S.shape (clock.symm t)
  refine ⟨γ, clock 1, hT, hγ, ?_, ?_, ?_⟩
  · change S.shape (clock.symm 0) = (a,0)
    simp [hinv0, NormalizedShoot.shape]
  · change S.shape (clock.symm (clock 1)) = (0,-a*S.u 1)
    simp [NormalizedShoot.shape]
  · intro t ht
    have hl : 0 ≤ clock.symm t := by
      have ht0 : clock 0 ≤ t := by rw [hclock0]; exact ht.1
      simpa using clock.symm.monotone ht0
    have hr : clock.symm t ≤ 1 := by simpa using clock.symm.monotone ht.2
    change a*(1-(clock.symm t)^2) ∈ Icc (0:ℝ) a
    have hb : (clock.symm t)^2 ≤ (1:ℝ)^2 := (sq_le_sq₀ hl (by norm_num)).2 hr
    refine ⟨mul_nonneg ha.le (by linarith), ?_⟩
    exact mul_le_of_le_one_right ha.le (by linarith [sq_nonneg (clock.symm t)])

theorem normalized_match_yields_amplitude {μ a : ℝ} (ha : 0 < a)
    (minus : NormalizedShoot μ a) (plus : NormalizedShoot (-μ) a)
    (heq : plus.u 1 = minus.u 1) : IsVdpAmplitude μ a := by
  obtain ⟨f, T, hT, hf, hf0, hfT, hfB⟩ := minus.exists_physicalArc ha
  obtain ⟨g, W, hW, hg, hg0, hgW, hgB⟩ := plus.exists_physicalArc ha
  apply matchedArcs_yield_periodicAmplitude ha hT hW hf hg hf0 hg0
  · simp [hfT]
  · simp [hgW]
  · simp [hfT, hgW, heq]
  · exact hfB
  · exact hgB

#print axioms NormalizedShoot.exists_physicalArc
#print axioms NormalizedShoot.exists_physicalClock
#print axioms normalized_match_yields_amplitude

end VdPUnimodality
