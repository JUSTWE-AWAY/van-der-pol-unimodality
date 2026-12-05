import NormalizedOrbit
import StrongSpeedEnvelope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option Elab.async false

namespace VdPUnimodality

open Set

private theorem constant_of_zero_derivative {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f 0 t) :
    ∀ t ∈ Icc (0:ℝ) 1, f t = f 0 := by
  have hm := VdpStrong.mono_from_derivative hc (fun t ht => ⟨0, le_rfl, hd t ht⟩)
  have ha := VdpStrong.anti_from_derivative hc (fun t ht => ⟨0, le_rfl, hd t ht⟩)
  intro t ht
  exact le_antisymm (ha ⟨le_rfl, by norm_num⟩ ht ht.1) (hm ⟨le_rfl, by norm_num⟩ ht ht.1)

private theorem time_sq_le_one {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : t^2 ≤ 1 := by
  simpa using (sq_le_sq₀ ht.1 (by norm_num : 0 ≤ (1:ℝ))).2 ht.2

/-- The exact normalized speed at zero damping, derived from the scalar
shooting equation by differentiating the squared energy. -/
theorem harmonic_speed {a : ℝ} (S : NormalizedShoot 0 a) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : S.u t = Real.sqrt (2-t^2) := by
  let E : ℝ → ℝ := fun x => (x*S.u x)^2 - x^2*(2-x^2)
  have hEcont : ContinuousOn E (Icc 0 1) := by
    have hu : ContinuousOn S.u (Icc 0 1) := fun x hx => (S.deriv x hx).continuousWithinAt
    exact ((continuousOn_id.mul hu).pow 2).sub
      ((continuousOn_id.pow 2).mul (continuousOn_const.sub (continuousOn_id.pow 2)))
  have hEzero : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt E 0 x := by
    intro x hx
    have hxc : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    have hd := (S.deriv x hxc).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hq : HasDerivAt (fun y => y*S.u y) (S.u x + x*S.du x) x := by
      simpa using (hasDerivAt_id x).fun_mul hd
    have heq := S.equation x hxc
    simp at heq
    have hq' : HasDerivAt (fun y => y*S.u y) (2*(1-x^2)/S.u x) x := by
      rw [add_comm] at hq
      rwa [heq] at hq
    have hr := (hasDerivAt_pow 2 x).mul ((hasDerivAt_pow 2 x).const_sub (2:ℝ))
    convert (hq'.pow 2).sub hr using 1
    norm_num
    field_simp [(S.positive x hxc).ne']
    ring
  have hEt := constant_of_zero_derivative hEcont hEzero t ht
  change (t*S.u t)^2 - t^2*(2-t^2) = (0*S.u 0)^2 - 0^2*(2-0^2) at hEt
  norm_num at hEt
  have hsq : (S.u t)^2 = 2-t^2 := by
    rcases ht.1.eq_or_lt with h | h
    · subst t
      have hS : S.u 0=2/S.u 0 := by simpa using S.equation 0 ht
      simpa [pow_two] using (eq_div_iff (S.positive 0 ht).ne').mp hS
    · have h0 : t^2 ≠ 0 := pow_ne_zero 2 h.ne'
      apply mul_left_cancel₀ h0
      rw [← mul_pow]
      linarith
  have hrad : 0 ≤ 2-t^2 := by linarith [time_sq_le_one ht]
  apply (sq_eq_sq₀ (S.positive t ht).le (Real.sqrt_nonneg _)).mp
  rwa [Real.sq_sqrt hrad]

private noncomputable def speed (t : ℝ) : ℝ := Real.sqrt (2-t^2)
private noncomputable def weight (t : ℝ) : ℝ := t^2*speed t
private noncomputable def primitive (t : ℝ) : ℝ := (t*speed t)^3*(1-t^2)/2

private theorem weight_ge_square {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t^2 ≤ weight t := by
  have hrad : (1:ℝ)^2 ≤ 2-t^2 := by norm_num; linarith [time_sq_le_one ht]
  have hs : 1 ≤ speed t := by
    unfold speed
    exact (Real.le_sqrt (by norm_num) (by linarith)).2 hrad
  unfold weight
  exact le_mul_of_one_le_right (sq_nonneg _) hs

private theorem speed_deriv {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt speed (-t/speed t) t := by
  have hrad : 0 < 2-t^2 := by linarith [time_sq_le_one ht]
  have hh := (Real.hasDerivAt_sqrt hrad.ne').comp t ((hasDerivAt_pow 2 t).const_sub (2:ℝ))
  convert hh using 1
  · rfl
  · norm_num
    field_simp [speed, (Real.sqrt_pos.2 hrad).ne']
    rfl

private theorem primitive_deriv {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt primitive (weight t*(4*(1-t^2)^2-1)) t := by
  have hrad : 0 < 2-t^2 := by linarith [time_sq_le_one ht]
  have hpos : 0 < speed t := Real.sqrt_pos.2 hrad
  have hsq : (speed t)^2 = 2-t^2 := Real.sq_sqrt hrad.le
  have hfirst := (hasDerivAt_id t).fun_mul (speed_deriv ht)
  have hfirst' : HasDerivAt (fun r => r * speed r) (2*(1-t^2)/speed t) t := by
    convert hfirst using 1
    · rfl
    · change _ = 1*speed t + t*(-t/speed t)
      rw [one_mul]
      field_simp [hpos.ne']
      nlinarith
  have hpoly := (hasDerivAt_pow 2 t).const_sub (1:ℝ)
  convert ((hfirst'.pow 3).mul hpoly).div_const (2:ℝ) using 1
  all_goals first
  | rfl
  | norm_num [weight]
    field_simp [hpos.ne']
    ring_nf
    linear_combination t^4 * hsq

private theorem weight_mul_sensitivity {a t : ℝ} {p : ℝ → ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1)
    (hp : HasDerivAt p (-(1 + 2*(1-t^2)/(speed t)^2)/t*p t
      + 2*(a^2*(1-t^2)^2-1)) t) :
    HasDerivAt (fun r => weight r*p r) (2*weight t*(a^2*(1-t^2)^2-1)) t := by
  have htc : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hrad : 0 < 2-t^2 := by linarith [time_sq_le_one htc]
  have hpos : 0 < speed t := Real.sqrt_pos.2 hrad
  have hsq : (speed t)^2 = 2-t^2 := Real.sq_sqrt hrad.le
  have hw := (hasDerivAt_pow 2 t).mul (speed_deriv htc)
  convert hw.mul hp using 1
  all_goals first
  | rfl
  | norm_num [weight]
    field_simp [ht.1.ne', hpos.ne']
    ring_nf
    linear_combination -(p t) * hsq

/-- Exact cancellation of the balanced forcing at a=2 and a rational
initial-slope lower bound for every a≥2. No π calculation is required. -/
theorem harmonic_sensitivity_at_section {a : ℝ} {p : ℝ → ℝ}
    (ha : 2 ≤ a)
    (hp : ContinuousOn p (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt p
      (-(1 + 2*(1-t^2)/(speed t)^2)/t * p t + 2*(a^2*(1-t^2)^2-1)) t) :
    (a^2-4)/6 ≤ p 1 ∧ (a = 2 → p 1 = 0) := by
  let Y : ℝ → ℝ := fun t => weight t*p t - (a^2/2)*primitive t - (a^2-4)/6*t^3
  have hc : ContinuousOn Y (Icc 0 1) := by
    unfold Y weight primitive speed
    fun_prop
  have hy (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt Y ((a^2-4)/2*(weight t-t^2)) t := by
    have he := weight_mul_sensitivity ht (hd t ht)
    have hP := (primitive_deriv (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1.le, ht.2.le⟩)).const_mul (a^2/2)
    have hC := (hasDerivAt_pow 3 t).const_mul ((a^2-4)/6)
    convert (he.sub hP).sub hC using 1
    norm_num
    ring
  have hY0 : Y 0 = 0 := by simp [Y, weight, primitive]
  have hY1 : Y 1 = p 1 - (a^2-4)/6 := by norm_num [Y, weight, primitive, speed]
  have hmono := VdpStrong.mono_from_derivative hc (fun t ht =>
    ⟨_, mul_nonneg (by nlinarith)
      (sub_nonneg.mpr (weight_ge_square ⟨ht.1.le, ht.2.le⟩)), hy t ht⟩)
  have hge := hmono (show (0:ℝ) ∈ Icc 0 1 by simp) (show (1:ℝ) ∈ Icc 0 1 by simp) (by norm_num)
  rw [hY0, hY1] at hge
  refine ⟨sub_nonneg.mp hge, fun heq => ?_⟩
  have hzero := constant_of_zero_derivative hc
    (fun t ht => by simpa [heq, show (2:ℝ)^2-4=0 by norm_num] using hy t ht) 1 (by simp)
  rw [hY0, hY1, heq] at hzero
  norm_num at hzero
  exact hzero

#print axioms harmonic_speed
#print axioms harmonic_sensitivity_at_section

end VdPUnimodality
