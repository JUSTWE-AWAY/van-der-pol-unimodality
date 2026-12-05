module

public import StrongScaledODE
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

@[expose] public section

open Set

namespace VdpStrong

noncomputable def d20 : ℝ := 5/8
noncomputable def cFold : ℝ := 79/100
noncomputable def J (alpha C r : ℝ) : ℝ := 2*r-alpha*r^2+2*C*H alpha r

theorem deriv_J (alpha C r : ℝ) :
    HasDerivAt (J alpha C) (2-2*alpha*r+2*C*(2*r-alpha*r^2)) r := by
  unfold J
  have hlin := (hasDerivAt_id r).const_mul (2:ℝ)
  have hp := (hasDerivAt_pow 2 r).const_mul alpha
  have hs : HasDerivAt (fun t : ℝ => 2*t-alpha*t^2) (2-2*alpha*r) r := by
    convert hlin.sub hp using 1
    · funext t
      rfl
    · norm_num
      ring
  exact hs.add ((deriv_H alpha r).const_mul (2*C))

/-- A stronger lower fold bound than is needed in the M=20 grid.
Proof by integrating the squared speed over [-5/8,0].
No exponential-tail estimate is required.
-/
theorem prefold_lower
    {P : ℝ → ℝ} {alpha : ℝ} (ha : 0≤alpha)
    (hc : ContinuousOn P (Icc (-d20) 0))
    (hm : MonotoneOn P (Icc (-d20) 0))
    (hp : ∀ r ∈ Ioo (-d20) 0, 0<P r)
    (hP0 : 0≤P 0)
    (hd : ∀ r ∈ Ioo (-d20) 0,
      HasDerivAt P ((1-alpha*r)/P r+2*r-alpha*r^2) r) :
    cFold < P 0 := by
  let W : ℝ → ℝ := fun r => (P r)^2-J alpha (P 0) r
  have hJc : ContinuousOn (J alpha (P 0)) (Icc (-d20) 0) := by
    unfold J H
    fun_prop
  have hWc : ContinuousOn W (Icc (-d20) 0) := (hc.pow 2).sub hJc
  have hWmono : MonotoneOn W (Icc (-d20) 0) := by
    apply mono_from_derivative hWc
    intro r hr
    have hP := hp r hr
    have hm0 : P r≤P 0 :=
      hm ⟨hr.1.le,hr.2.le⟩ ⟨by norm_num [d20],le_rfl⟩ hr.2.le
    have hD : 2*r-alpha*r^2≤0 := by
      linarith [hr.2,mul_nonneg ha (sq_nonneg r)]
    have hprod : 0≤(P r-P 0)*(2*r-alpha*r^2) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hm0) hD
    have hWder : HasDerivAt W (2*(P r-P 0)*(2*r-alpha*r^2)) r := by
      convert ((hd r hr).pow 2).sub (deriv_J alpha (P 0) r) using 1
      norm_num
      field_simp [hP.ne']
      ring
    exact ⟨_,by linarith,hWder⟩
  have hdpos : 0<d20 := by norm_num [d20]
  have hle := hWmono ⟨le_rfl,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)
  change (P (-d20))^2-J alpha (P 0) (-d20) ≤
    (P 0)^2-J alpha (P 0) 0 at hle
  have hineq : 2*d20+alpha*d20^2-
      2*P 0*(d20^2+alpha*d20^3/3) ≤ (P 0)^2 := by
    unfold J H at hle
    nlinarith [sq_nonneg (P (-d20))]
  by_contra! hbad
  have hc0 : 0≤cFold := by norm_num [cFold]
  have hsq : (P 0)^2≤cFold^2 := (sq_le_sq₀ hP0 hc0).2 hbad
  have hcoef : 0≤d20^2+alpha*d20^3/3 := by positivity
  have hprod := mul_le_mul_of_nonneg_right hbad hcoef
  norm_num [d20,cFold] at hineq hsq hprod
  nlinarith

theorem N_cap_at_d20 {alpha : ℝ} (ha : 0≤alpha) (ha7 : alpha≤1/7) :
    N alpha (-d20) ≤ 61/70 := by
  unfold N
  apply (div_le_iff₀ (N_denom_pos ha (by norm_num [d20]))).2
  norm_num [d20]
  linarith

/-- Upper fold bound using the moving-nullcline cap and a squared-speed
derivative estimate over [-5/8,0]. -/
theorem prefold_upper
    {P : ℝ → ℝ} {alpha : ℝ} (ha : 0≤alpha) (ha7 : alpha≤1/7)
    (hc : ContinuousOn P (Icc (-d20) 0))
    (hp : ∀ r ∈ Icc (-d20) 0, 0<P r)
    (hcap : P (-d20)≤N alpha (-d20))
    (hd : ∀ r ∈ Ioo (-d20) 0,
      HasDerivAt P ((1-alpha*r)/P r+2*r-alpha*r^2) r) :
    P 0 < 3/2 := by
  have hdpos : 0<d20 := by norm_num [d20]
  have hPcap : P (-d20)≤61/70 := hcap.trans (N_cap_at_d20 ha ha7)
  have hm0 : -d20 ∈ Icc (-d20) 0 := ⟨le_rfl,by linarith⟩
  have hPcap2 : (P (-d20))^2≤(61/70:ℝ)^2 :=
    (sq_le_sq₀ (hp _ hm0).le (by norm_num)).2 hPcap
  let W : ℝ → ℝ := fun r => (P r)^2-(61/28)*r
  have hlincont : ContinuousOn (fun r : ℝ => (61/28:ℝ)*r) (Icc (-d20) 0) := by fun_prop
  have hWc : ContinuousOn W (Icc (-d20) 0) := (hc.pow 2).sub hlincont
  have hWanti : AntitoneOn W (Icc (-d20) 0) := by
    apply anti_from_derivative hWc
    intro r hr
    have hP := hp r ⟨hr.1.le,hr.2.le⟩
    have hD : 2*r-alpha*r^2≤0 := by linarith [hr.2,mul_nonneg ha (sq_nonneg r)]
    have hx0 : 0≤-r := by linarith [hr.2]
    have hxd : -r≤d20 := by linarith [hr.1]
    have h1 := mul_le_mul_of_nonneg_left hxd ha
    have h2 := mul_le_mul_of_nonneg_right ha7 hdpos.le
    have hX : 1-alpha*r≤61/56 := by
      norm_num [d20] at h1 h2
      linarith
    have hWder : HasDerivAt W
        (2*(1-alpha*r)+2*P r*(2*r-alpha*r^2)-61/28) r := by
      have hlin := (hasDerivAt_id r).const_mul (61/28:ℝ)
      convert ((hd r hr).pow 2).sub hlin using 1
      · funext t
        rfl
      · norm_num
        field_simp [hP.ne']
        ring
    have hprod : 2*P r*(2*r-alpha*r^2)≤0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hD
    exact ⟨_,by linarith,hWder⟩
  have hle := hWanti hm0 ⟨by linarith,le_rfl⟩ (by linarith)
  change (P 0)^2-(61/28:ℝ)*0 ≤
    (P (-d20))^2-(61/28:ℝ)*(-d20) at hle
  have hP0sq : (P 0)^2<(3/2:ℝ)^2 := by
    norm_num [d20] at hle hPcap2
    linarith [show (61/70:ℝ)^2+(61/28)*(5/8) < (3/2:ℝ)^2 by norm_num]
  by_contra! hn
  have hs := (sq_le_sq₀ (by norm_num : (0:ℝ)≤3/2)
    (hp 0 ⟨by linarith,le_rfl⟩).le).2 hn
  exact (not_le_of_gt hP0sq) hs

#print axioms prefold_lower
#print axioms N_cap_at_d20
#print axioms prefold_upper

end VdpStrong
