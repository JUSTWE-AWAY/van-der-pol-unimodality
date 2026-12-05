import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option Elab.async false

namespace VdPUnimodality

open Filter Set
open scoped Topology ContDiff

noncomputable section

abbrev Coordinates := ℝ × ℝ

/-- Derivatives of a two-variable shoot, with normalized time in the first
coordinate and damping in the second. -/
def dtime (U : Coordinates → ℝ) (z : Coordinates) : ℝ :=
  fderiv ℝ U z (1, 0)

def dparameter (U : Coordinates → ℝ) (z : Coordinates) : ℝ :=
  fderiv ℝ U z (0, 1)

theorem parameter_hasDerivAt {U : Coordinates → ℝ} {t m : ℝ}
    (h : DifferentiableAt ℝ U (t, m)) :
    HasDerivAt (fun x => U (t, x)) (dparameter U (t, m)) m := by
  have hline := (hasDerivAt_const m t).prodMk (hasDerivAt_id m)
  exact h.hasFDerivAt.comp_hasDerivAt m hline

theorem time_hasDerivAt {U : Coordinates → ℝ} {t m : ℝ}
    (h : DifferentiableAt ℝ U (t, m)) :
    HasDerivAt (fun x => U (x, m)) (dtime U (t, m)) t := by
  have hline := (hasDerivAt_id t).prodMk (hasDerivAt_const t m)
  exact h.hasFDerivAt.comp_hasDerivAt t hline

theorem dparameter_contDiffAt {U : Coordinates → ℝ} {n : ℕ∞ω} {z : Coordinates}
    (h : ContDiffAt ℝ (n + 1) U z) : ContDiffAt ℝ n (dparameter U) z :=
  h.fderiv_right_succ.clm_apply contDiffAt_const

private theorem mixed_directions {U : Coordinates → ℝ} {z : Coordinates}
    (h : ContDiffAt ℝ 2 U z) :
    dtime (dparameter U) z = dparameter (dtime U) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ U) z :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hD (v w : Coordinates) :
      fderiv ℝ (fun q => fderiv ℝ U q v) z w =
        fderiv ℝ (fderiv ℝ U) z w v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have hsym := h.isSymmSndFDerivAt (by simp)
  exact (hD (0, 1) (1, 0)).trans ((hsym.eq (1, 0) (0, 1)).trans (hD (1, 0) (0, 1)).symm)

def shootDrift (t u : ℝ) : ℝ := (2 * (1 - t^2) / u - u) / t

def drift_u (t u : ℝ) : ℝ := -(1 + 2 * (1 - t^2) / u^2) / t

def drift_uu (t u : ℝ) : ℝ := 4 * (1 - t^2) / (t * u^3)

def drift_uuu (t u : ℝ) : ℝ := -12 * (1 - t^2) / (t * u^4)

private theorem shootDrift_hasDerivAt {t u : ℝ} (ht : t ≠ 0) (hu : u ≠ 0) :
    HasDerivAt (shootDrift t) (drift_u t u) u := by
  have hq := (hasDerivAt_const u (2 * (1 - t^2))).div (hasDerivAt_id u) hu
  convert (hq.sub (hasDerivAt_id u)).div_const t using 1
  · rfl
  · simp [drift_u]
    field_simp
    ring

private theorem drift_u_hasDerivAt {t u : ℝ} (ht : t ≠ 0) (hu : u ≠ 0) :
    HasDerivAt (drift_u t) (drift_uu t u) u := by
  have hq := (hasDerivAt_const u (2 * (1 - t^2))).div ((hasDerivAt_id u).pow 2) (pow_ne_zero _ hu)
  convert ((hq.const_add 1).neg).div_const t using 1
  · rfl
  · simp [drift_uu]
    field_simp
    ring

private theorem drift_uu_hasDerivAt {t u : ℝ} (ht : t ≠ 0) (hu : u ≠ 0) :
    HasDerivAt (drift_uu t) (drift_uuu t u) u := by
  have hd := ((hasDerivAt_id u).pow 3).const_mul t
  convert (hasDerivAt_const u (4 * (1 - t^2))).div hd (mul_ne_zero ht (pow_ne_zero _ hu)) using 1
  · rfl
  · simp [drift_uuu]
    field_simp
    ring

private theorem along_parameter_eventually {F G : Coordinates → ℝ} {t m : ℝ}
    (h : F =ᶠ[𝓝 (t, m)] G) :
    (fun x => F (t, x)) =ᶠ[𝓝 m] (fun x => G (t, x)) :=
  ((continuousAt_const.prodMk continuousAt_id :
    ContinuousAt (fun x : ℝ => (t, x)) m).tendsto.eventually h)

private theorem parameter_deriv_eq_of_eventually {F G : Coordinates → ℝ} {t m y : ℝ}
    (h : F =ᶠ[𝓝 (t, m)] G)
    (hF : DifferentiableAt ℝ F (t, m)) (hG : HasDerivAt (fun x => G (t, x)) y m) :
    dparameter F (t, m) = y :=
  (parameter_hasDerivAt hF).unique (hG.congr_of_eventuallyEq (along_parameter_eventually h))

/-- Local smooth shooting equation with scalar additive forcing, which is
affine in the damping parameter. -/
structure SmoothShoot (U : Coordinates → ℝ) (Ω : Set Coordinates) (force : ℝ → ℝ) : Prop where
  isOpen_region : IsOpen Ω
  smooth : ContDiffOn ℝ 4 U Ω
  time_ne : ∀ z ∈ Ω, z.1 ≠ 0
  speed_ne : ∀ z ∈ Ω, U z ≠ 0
  equation : ∀ z ∈ Ω, dtime U z = shootDrift z.1 (U z) + z.2 * force z.1

variable {U : Coordinates → ℝ} {Ω : Set Coordinates} {force : ℝ → ℝ}

private theorem SmoothShoot.smoothAt (h : SmoothShoot U Ω force) {z : Coordinates} (hz : z ∈ Ω) :
    ContDiffAt ℝ 4 U z := (h.smooth z hz).contDiffAt (h.isOpen_region.mem_nhds hz)

/-- First parameter variation, proved by differentiating the shooting equation
and commuting the two real partial derivatives. -/
theorem SmoothShoot.firstVariation (h : SmoothShoot U Ω force) {t m : ℝ} (hz : (t, m) ∈ Ω) :
    dtime (dparameter U) (t, m) =
      drift_u t (U (t, m)) * dparameter U (t, m) + force t := by
  have hs : ContDiffAt ℝ 2 U (t, m) := (h.smoothAt hz).of_le (by norm_num)
  have hu := parameter_hasDerivAt (hs.differentiableAt (by norm_num))
  have hf := (shootDrift_hasDerivAt (h.time_ne _ hz) (h.speed_ne _ hz)).comp m hu
  have hp := hf.fun_add ((hasDerivAt_id m).mul_const (force t))
  rw [mixed_directions hs]
  have hm := (hs.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := ((1, 0) : Coordinates)))
  apply parameter_deriv_eq_of_eventually
    (G := fun z => shootDrift z.1 (U z) + z.2 * force z.1)
    (eventually_of_mem (h.isOpen_region.mem_nhds hz) h.equation)
    (hm.differentiableAt one_ne_zero)
  simpa only [Function.comp_apply, id_eq, one_mul] using hp

theorem SmoothShoot.secondVariation (h : SmoothShoot U Ω force) {t m : ℝ} (hz : (t, m) ∈ Ω) :
    dtime (dparameter (dparameter U)) (t, m) =
      drift_u t (U (t, m)) * dparameter (dparameter U) (t, m) +
        drift_uu t (U (t, m)) * (dparameter U (t, m))^2 := by
  have hs := h.smoothAt hz
  have hsP : ContDiffAt ℝ 2 (dparameter U) (t, m) :=
    dparameter_contDiffAt (hs.of_le (by norm_num))
  have hu := parameter_hasDerivAt (hs.differentiableAt (by norm_num))
  have hp := parameter_hasDerivAt (hsP.differentiableAt (by norm_num))
  have hd := (drift_u_hasDerivAt (h.time_ne _ hz) (h.speed_ne _ hz)).comp m hu
  have hR := (hd.mul hp).add_const (force t)
  rw [mixed_directions hsP]
  have hm := (hsP.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := ((1, 0) : Coordinates)))
  apply parameter_deriv_eq_of_eventually
    (G := fun z => drift_u z.1 (U z) * dparameter U z + force z.1)
  · apply eventually_of_mem (h.isOpen_region.mem_nhds hz)
    rintro ⟨x, y⟩ hxy
    exact h.firstVariation hxy
  · exact hm.differentiableAt one_ne_zero
  · convert hR using 1
    · rfl
    · simp only [Function.comp_apply]
      ring

theorem SmoothShoot.thirdVariation (h : SmoothShoot U Ω force) {t m : ℝ} (hz : (t, m) ∈ Ω) :
    dtime (dparameter (dparameter (dparameter U))) (t, m) =
      drift_u t (U (t, m)) * dparameter (dparameter (dparameter U)) (t, m) +
        3 * drift_uu t (U (t, m)) * dparameter U (t, m) * dparameter (dparameter U) (t, m) +
        drift_uuu t (U (t, m)) * (dparameter U (t, m))^3 := by
  have hs := h.smoothAt hz
  have hsP : ContDiffAt ℝ 3 (dparameter U) (t, m) := dparameter_contDiffAt hs
  have hsZ : ContDiffAt ℝ 2 (dparameter (dparameter U)) (t, m) := dparameter_contDiffAt hsP
  have hu := parameter_hasDerivAt (hs.differentiableAt (by norm_num))
  have hp := parameter_hasDerivAt (hsP.differentiableAt (by norm_num))
  have hZ := parameter_hasDerivAt (hsZ.differentiableAt (by norm_num))
  have hu1 := (drift_u_hasDerivAt (h.time_ne _ hz) (h.speed_ne _ hz)).comp m hu
  have hu2 := (drift_uu_hasDerivAt (h.time_ne _ hz) (h.speed_ne _ hz)).comp m hu
  have hR := (hu1.mul hZ).add (hu2.mul (hp.pow 2))
  rw [mixed_directions hsZ]
  have hm := (hsZ.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := ((1, 0) : Coordinates)))
  apply parameter_deriv_eq_of_eventually
    (G := fun z => drift_u z.1 (U z) * dparameter (dparameter U) z +
      drift_uu z.1 (U z) * (dparameter U z)^2)
  · apply eventually_of_mem (h.isOpen_region.mem_nhds hz)
    rintro ⟨x, y⟩ hxy
    exact h.secondVariation hxy
  · exact hm.differentiableAt one_ne_zero
  · convert hR using 1
    · rfl
    · simp only [Function.comp_apply, Pi.pow_apply]
      ring

/-- Differentiate a smooth scalar shoot with respect to a parameter that
enters through an arbitrary additive forcing. -/
theorem variationOfAdditiveForcing {U F : Coordinates → ℝ} {t m q : ℝ}
    (hs : ContDiffAt ℝ 2 U (t,m)) (ht : t ≠ 0) (hu : U (t,m) ≠ 0)
    (he : dtime U =ᶠ[𝓝 (t,m)] (fun z => shootDrift z.1 (U z)+F z))
    (hf : HasDerivAt (fun z => F (t,z)) q m) :
    dtime (dparameter U) (t,m) = drift_u t (U (t,m))*dparameter U (t,m)+q := by
  have h := ((shootDrift_hasDerivAt ht hu).comp m
    (parameter_hasDerivAt (hs.differentiableAt (by norm_num)))).fun_add hf
  rw [mixed_directions hs]
  have hm := (hs.fderiv_right (m:=1) (by norm_num)).clm_apply
    (contDiffAt_const (c := ((1,0):Coordinates)))
  exact parameter_deriv_eq_of_eventually he (hm.differentiableAt one_ne_zero) h

theorem time_of_parameter_partial {U F : Coordinates → ℝ} {t m q : ℝ}
    (hs : ContDiffAt ℝ 2 U (t,m)) (he : dtime U =ᶠ[𝓝 (t,m)] F)
    (hf : HasDerivAt (fun z => F (t,z)) q m) :
    dtime (dparameter U) (t,m) = q := by
  rw [mixed_directions hs]
  have hm := (hs.fderiv_right (m:=1) (by norm_num)).clm_apply
    (contDiffAt_const (c := ((1,0):Coordinates)))
  exact parameter_deriv_eq_of_eventually he (hm.differentiableAt one_ne_zero) hf

#print axioms SmoothShoot.firstVariation
#print axioms SmoothShoot.secondVariation
#print axioms SmoothShoot.thirdVariation
#print axioms variationOfAdditiveForcing
#print axioms time_of_parameter_partial

end

end VdPUnimodality
