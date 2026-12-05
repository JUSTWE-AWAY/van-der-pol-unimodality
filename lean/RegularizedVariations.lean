import ShootingVariations
import TriangleBarriers
import Mathlib.Tactic.FieldSimp

set_option Elab.async false

namespace VdPUnimodality

/-- Time-normalization of the first damping derivative used by the compact
certificate. The theorem is for positive normalized time. -/
theorem regularized_first_variation {p : ℝ → ℝ} {t u F : ℝ}
    (ht : t ≠ 0) (hu : u ≠ 0)
    (hp : HasDerivAt p (drift_u t u*p t+F) t) :
    let r : ℝ → ℝ := fun s => p s/s
    HasDerivAt r ((F-(2+2*(1-t^2)/u^2)*r t)/t) t := by
  dsimp only
  convert hp.div (hasDerivAt_id t) ht using 1
  · rfl
  · simp only [id_eq, mul_one, drift_u]
    field_simp [ht,hu]
    ring

theorem regularized_second_variation {p z : ℝ → ℝ} {t u : ℝ}
    (ht : t ≠ 0) (hu : u ≠ 0)
    (hz : HasDerivAt z (drift_u t u*z t+drift_uu t u*(p t)^2) t) :
    let r := p t/t
    let s : ℝ → ℝ := fun x => z x/x^2
    HasDerivAt s ((4*(1-t^2)*r^2/u^3-(3+2*(1-t^2)/u^2)*s t)/t) t := by
  dsimp only
  convert hz.div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht) using 1
  norm_num [drift_u,drift_uu]
  field_simp [ht,hu]
  ring

theorem firstResidual_of_regularized {t u F r : ℝ} (ht : t ≠ 0) (hu : u ≠ 0) :
    OdaniUnimodal.firstResidual t u F r ((F-(2+2*(1-t^2)/u^2)*r)/t) = 0 := by
  unfold OdaniUnimodal.firstResidual
  field_simp [ht,hu]
  ring

theorem secondResidual_of_regularized {t u r s : ℝ} (ht : t ≠ 0) (hu : u ≠ 0) :
    OdaniUnimodal.secondResidual t u r s
      ((4*(1-t^2)*r^2/u^3-(3+2*(1-t^2)/u^2)*s)/t) = 0 := by
  unfold OdaniUnimodal.secondResidual
  field_simp [ht,hu]
  ring

#print axioms regularized_first_variation
#print axioms regularized_second_variation
#print axioms firstResidual_of_regularized
#print axioms secondResidual_of_regularized

end VdPUnimodality
