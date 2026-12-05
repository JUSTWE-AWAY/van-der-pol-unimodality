module

public import StrongLogJoin
public import StrongBranch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

@[expose] public section

open Set

namespace VdpStrong

noncomputable def scaleArg (alpha A r : ℝ) : ℝ := A-1+alpha*r

noncomputable def scaledP (alpha A : ℝ) (p : ℝ → ℝ) (r : ℝ) : ℝ :=
  p (scaleArg alpha A r)/alpha^2

noncomputable def scaledQ (alpha A : ℝ) (z : ℝ → ℝ) (r : ℝ) : ℝ :=
  alpha*z (scaleArg alpha A r)

theorem scaleArg_start {alpha A : ℝ} (ha : 0<alpha) :
    scaleArg alpha A ((1-A)/alpha)=0 := by
  unfold scaleArg
  field_simp [ha.ne']
  ring

theorem scaleArg_end {alpha A : ℝ} (ha : 0<alpha) :
    scaleArg alpha A (1/alpha)=A := by
  unfold scaleArg
  field_simp [ha.ne']
  ring

theorem scaleArg_maps_Icc {alpha A : ℝ} (ha : 0<alpha) :
    MapsTo (scaleArg alpha A) (Icc ((1-A)/alpha) (1/alpha)) (Icc 0 A) := by
  intro r hr
  have hl := (div_le_iff₀ ha).1 hr.1
  have hu := (le_div_iff₀ ha).1 hr.2
  exact ⟨by unfold scaleArg; nlinarith,by unfold scaleArg; nlinarith⟩

theorem scaleArg_maps_Ioo {alpha A : ℝ} (ha : 0<alpha) :
    MapsTo (scaleArg alpha A) (Ioo ((1-A)/alpha) (1/alpha)) (Ioo 0 A) := by
  intro r hr
  have hl := (div_lt_iff₀ ha).1 hr.1
  have hu := (lt_div_iff₀ ha).1 hr.2
  exact ⟨by unfold scaleArg; nlinarith,by unfold scaleArg; nlinarith⟩

theorem deriv_scaleArg (alpha A r : ℝ) :
    HasDerivAt (scaleArg alpha A) alpha r := by
  unfold scaleArg
  simpa using ((hasDerivAt_id r).const_mul alpha).const_add (A-1)

theorem scaledP_cont {alpha A : ℝ} {p : ℝ → ℝ} (ha : 0<alpha)
    (hc : ContinuousOn p (Icc (0:ℝ) A)) :
    ContinuousOn (scaledP alpha A p) (Icc ((1-A)/alpha) (1/alpha)) := by
  have harg : Continuous (scaleArg alpha A) := by
    unfold scaleArg
    fun_prop
  exact (hc.comp' harg.continuousOn (scaleArg_maps_Icc ha)).div_const _

theorem scaledQ_cont {alpha A : ℝ} {z : ℝ → ℝ} (ha : 0<alpha)
    (hc : ContinuousOn z (Icc (0:ℝ) A)) :
    ContinuousOn (scaledQ alpha A z) (Icc ((1-A)/alpha) (1/alpha)) := by
  have harg : Continuous (scaleArg alpha A) := by
    unfold scaleArg
    fun_prop
  exact continuousOn_const.mul (hc.comp' harg.continuousOn (scaleArg_maps_Icc ha))

theorem scaledP_pos {alpha A : ℝ} {p : ℝ → ℝ} (ha : 0<alpha)
    (hp : ∀ s ∈ Ioo (0:ℝ) A, 0<p s) :
    ∀ r ∈ Ioo ((1-A)/alpha) (1/alpha), 0<scaledP alpha A p r := by
  intro r hr
  exact div_pos (hp _ ((scaleArg_maps_Ioo ha) hr)) (pow_pos ha _)

theorem scaledP_ode {alpha A : ℝ} (ha : 0<alpha)
    (S : ShootingBranch (alpha^3) A (-1)) :
    ∀ r ∈ Ioo ((1-A)/alpha) (1/alpha),
      HasDerivAt (scaledP alpha A S.p)
        ((1-alpha*r)/scaledP alpha A S.p r+2*r-alpha*r^2) r := by
  intro r hr
  have hs := (scaleArg_maps_Ioo ha) hr
  have hS := (S.p_ode _ hs).comp r (deriv_scaleArg alpha A r)
  have hP := S.p_pos _ hs
  unfold scaledP
  convert hS.div_const (alpha^2) using 1
  · rfl
  rw [show A-scaleArg alpha A r=1-alpha*r by unfold scaleArg; ring]
  field_simp [ha.ne',hP.ne']
  ring

theorem scaledQ_ode {alpha A : ℝ} (ha : 0<alpha)
    (S : ShootingBranch (alpha^3) A (-1)) :
    ∀ r ∈ Ioo ((1-A)/alpha) (1/alpha),
      HasDerivAt (scaledQ alpha A S.z)
        ((1-alpha*r)*(scaledP alpha A S.p r-scaledQ alpha A S.z r)/
          (scaledP alpha A S.p r)^2) r := by
  intro r hr
  have hs := (scaleArg_maps_Ioo ha) hr
  have hS := (S.z_ode _ hs).comp r (deriv_scaleArg alpha A r)
  have hP := S.p_pos _ hs
  unfold scaledQ scaledP
  convert hS.const_mul alpha using 1
  · rfl
  rw [show A-scaleArg alpha A r=1-alpha*r by unfold scaleArg; ring]
  field_simp [ha.ne',hP.ne']

/-- Lower bound on the unscaled negative sensitivity, without assuming any
fold estimate or the scaled ODE separately. -/
theorem physical_minus_lower20 {alpha mu A : ℝ}
    (ha : 0<alpha) (hmu : 20≤mu) (hrel : alpha^3*mu^2=1) (hA : 2≤A)
    (S : ShootingBranch (alpha^3) A (-1)) :
    (191:ℝ)/200<alpha*S.z A := by
  have hP0 : scaledP alpha A S.p ((1-A)/alpha)=0 := by
    unfold scaledP
    rw [scaleArg_start ha,S.p_zero,zero_div]
  have hQ0 : scaledQ alpha A S.z ((1-A)/alpha)=0 := by
    unfold scaledQ
    rw [scaleArg_start ha,S.z_zero,mul_zero]
  have hh := scaled_Q_final_mu20 ha hmu hrel hA
    (scaledP_cont ha S.p_cont) (scaledQ_cont ha S.z_cont)
    hP0 hQ0 (scaledP_pos ha S.p_pos) (scaledP_ode ha S) (scaledQ_ode ha S)
  simpa only [scaledQ,scaleArg_end ha] using hh

#print axioms scaledP_ode
#print axioms scaledQ_ode
#print axioms physical_minus_lower20

end VdpStrong
