module

public import StrongPhysicalODE
public import StrongPlusBound
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace VdpStrong

/-- On the strong damping tail, the positive shooting sensitivity is strictly
smaller than the negative shooting sensitivity. Both hypotheses supply the
unscaled spatial shooting equations, with no endpoint estimates postulated. -/
theorem physical_sensitivity_compare20 {alpha mu A : ℝ}
    (ha : 0 < alpha) (hmu : 20 ≤ mu) (hrel : alpha ^ 3 * mu ^ 2 = 1)
    (hA : 2 ≤ A) (hAup : A < 81 / 40)
    (plus : ShootingBranch (alpha ^ 3) A 1) (minus : ShootingBranch (alpha ^ 3) A (-1)) :
    plus.z A < minus.z A := by
  have hmu2 : (400 : ℝ) ≤ mu ^ 2 := by nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hmu2 (pow_nonneg ha.le 3)
  rw [hrel] at hscaled
  have he : alpha ^ 3 ≤ 1 / 400 := by linarith
  have hplus := physical_plus_upper (pow_pos ha 3) he hA hAup plus
  rw [Real.log_pow] at hplus
  have hup : plus.z A < 3 - 2 * Real.log alpha := by
    norm_num at hplus
    linarith
  have hlt := scaled_plus_log_bound ha (alpha_lt_17_125 ha hmu hrel).le hup
  have hgt := physical_minus_lower20 ha hmu hrel hA minus
  exact lt_of_mul_lt_mul_left (hlt.trans hgt) ha.le

private theorem invSquare_deriv {mu : ℝ} (hmu : mu ≠ 0) :
    HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-2 / mu ^ 3) mu := by
  convert (hasDerivAt_pow 2 mu).inv (pow_ne_zero 2 hmu) using 1
  norm_num
  field_simp [hmu]

/-- At a match the term differentiating the outside factor μ vanishes.
This identifies the sign of the normalized mismatch derivative. -/
theorem normalized_mismatch_derivative {R : ℝ → ℝ} {mu a zplus zminus : ℝ}
    (hmu : 0 < mu) (ha : 0 < a) (hzero : R ((mu^2)⁻¹) = 0)
    (hR : HasDerivAt R (zplus - zminus) ((mu^2)⁻¹)) :
    HasDerivAt (fun m : ℝ => m / a * R ((m^2)⁻¹))
      ((2 / (a * mu^2)) * (zminus - zplus)) mu := by
  have hscale := (hasDerivAt_id mu).div_const a
  have hin := hR.comp mu (invSquare_deriv hmu.ne')
  convert hscale.mul hin using 1
  · rfl
  · simp only [id_eq, Function.comp_apply, hzero, mul_zero, zero_add]
    field_simp [ha.ne', hmu.ne']
    ring

theorem strongTail_normalized_mismatch_pos {R : ℝ → ℝ} {alpha mu a : ℝ}
    (ha : 0 < alpha) (hmu : 20 ≤ mu) (hrel : alpha^3*mu^2 = 1)
    (ha0 : 2 ≤ a) (haU : a < 81/40)
    (plus : ShootingBranch (alpha^3) a 1) (minus : ShootingBranch (alpha^3) a (-1))
    (hMatch : R ((mu^2)⁻¹) = 0)
    (hR : HasDerivAt R (plus.z a - minus.z a) ((mu^2)⁻¹)) :
    0 < deriv (fun m : ℝ => m / a * R ((m^2)⁻¹)) mu := by
  have hp : 0 < mu := by linarith
  have haq : 0 < a := by linarith
  rw [(normalized_mismatch_derivative hp haq hMatch hR).deriv]
  exact mul_pos (by positivity) (sub_pos.mpr (physical_sensitivity_compare20 ha hmu hrel ha0 haU plus minus))

#print axioms physical_sensitivity_compare20
#print axioms normalized_mismatch_derivative
#print axioms strongTail_normalized_mismatch_pos

end VdpStrong
