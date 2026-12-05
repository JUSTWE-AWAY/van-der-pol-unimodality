module

public import StrongBranch
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

@[expose] public section

open Set

namespace VdpStrong

noncomputable def vdpF (x : ℝ) : ℝ := x^3/3-x

noncomputable def plusGap (A s : ℝ) : ℝ := vdpF A-vdpF (A-s)

theorem deriv_vdpF (x : ℝ) : HasDerivAt vdpF (x^2-1) x := by
  unfold vdpF
  convert ((hasDerivAt_pow 3 x).div_const (3:ℝ)).sub (hasDerivAt_id x) using 1
  · rfl
  · norm_num

theorem deriv_plusGap (A s : ℝ) :
    HasDerivAt (plusGap A) ((A-s)^2-1) s := by
  unfold plusGap
  have hd := (deriv_vdpF (A-s)).comp s ((hasDerivAt_id s).const_sub A)
  convert hd.const_sub (vdpF A) using 1
  · rfl
  · norm_num

/-- Integration of the speed equation, performed as a derivative
comparison on a closed interval, not by evaluating the singular RHS at 0. -/
theorem plus_speed_gap {eps A : ℝ} (he : 0≤eps) (hA : 0≤A)
    (S : ShootingBranch eps A 1) :
    ∀ s ∈ Icc (0:ℝ) A, plusGap A s≤S.p s := by
  let W : ℝ → ℝ := fun s => S.p s-plusGap A s
  have hg : Continuous (plusGap A) := by
    unfold plusGap vdpF
    fun_prop
  have hWc : ContinuousOn W (Icc 0 A) := S.p_cont.sub hg.continuousOn
  have hWm : MonotoneOn W (Icc 0 A) := by
    apply mono_from_derivative hWc
    intro s hs
    have hd : HasDerivAt W (eps*(A-s)/S.p s) s := by
      convert (S.p_ode s hs).sub (deriv_plusGap A s) using 1
      ring
    exact ⟨_,div_nonneg (mul_nonneg he (sub_nonneg.mpr hs.2.le))
      (S.p_pos s hs).le,hd⟩
  have hW0 : W 0=0 := by
    unfold W plusGap
    rw [S.p_zero,sub_zero,sub_self,sub_zero]
  intro s hs
  have hh := hWm ⟨le_rfl,hA⟩ hs hs.1
  rw [hW0] at hh
  exact sub_nonneg.mp hh

theorem deriv_eSquareGap (eps A s : ℝ) :
    HasDerivAt (fun s : ℝ => eps*(A^2-(A-s)^2)) (2*eps*(A-s)) s := by
  have hd := ((((hasDerivAt_id s).const_sub A).pow 2).const_sub (A^2)).const_mul eps
  convert hd using 1
  · rfl
  · norm_num [id]
    ring

/-- On x≥1 the squared-speed equation gives a second lower bound. -/
theorem plus_speed_square {eps A : ℝ} (hA : 2≤A)
    (S : ShootingBranch eps A 1) :
    ∀ s ∈ Icc (0:ℝ) (A-1), eps*(A^2-(A-s)^2)≤(S.p s)^2 := by
  let W : ℝ → ℝ := fun s => (S.p s)^2-eps*(A^2-(A-s)^2)
  have hsub : Icc (0:ℝ) (A-1) ⊆ Icc 0 A := Icc_subset_Icc le_rfl (by linarith)
  have hg : Continuous (fun s : ℝ => eps*(A^2-(A-s)^2)) := by fun_prop
  have hWc : ContinuousOn W (Icc 0 (A-1)) :=
    ((S.p_cont.mono hsub).pow 2).sub hg.continuousOn
  have hWm : MonotoneOn W (Icc 0 (A-1)) := by
    apply mono_from_derivative hWc
    intro s hs
    have hsA : s ∈ Ioo (0:ℝ) A := ⟨hs.1,by linarith [hs.2]⟩
    have hp := S.p_pos s hsA
    have hx : (1:ℝ)≤A-s := by linarith [hs.2]
    have hx2 : (1:ℝ)^2≤(A-s)^2 := (sq_le_sq₀ (by norm_num) (by linarith)).2 hx
    have hd : HasDerivAt W (2*S.p s*((A-s)^2-1)) s := by
      convert ((S.p_ode s hsA).pow 2).sub (deriv_eSquareGap eps A s) using 1
      norm_num
      field_simp [hp.ne']
      ring
    exact ⟨_,mul_nonneg (by positivity) (by linarith),hd⟩
  have hW0 : W 0=0 := by
    unfold W
    rw [S.p_zero]
    ring
  intro s hs
  have hh := hWm ⟨le_rfl,by linarith⟩ hs hs.1
  rw [hW0] at hh
  exact sub_nonneg.mp hh

/-- The linear sensitivity with zero initial value is nonnegative. The
possible singularity of its coefficients at the initial point is harmless. -/
theorem branch_z_nonneg {eps A sigma : ℝ} (he : 0≤eps) (_hA : 0≤A)
    (S : ShootingBranch eps A sigma) :
    ∀ s ∈ Icc (0:ℝ) A, 0≤S.z s := by
  let w : ℝ → ℝ := fun s => -S.z s
  intro s hs
  have hsub : Icc (0:ℝ) s ⊆ Icc 0 A := Icc_subset_Icc le_rfl hs.2
  have hw : ContinuousOn w (Icc 0 s) := (S.z_cont.mono hsub).neg
  have hw0 : w 0≤0 := by unfold w; rw [S.z_zero,neg_zero]
  have hlocal : ∀ t ∈ Ioo (0:ℝ) s, 0<w t → ∃ d≤0, HasDerivAt w d t := by
    intro t ht hwt
    have htA : t ∈ Ioo (0:ℝ) A := ⟨ht.1,ht.2.trans_le hs.2⟩
    have hp := S.p_pos t htA
    have hx : 0≤A-t := sub_nonneg.mpr htA.2.le
    have hz : S.z t≤0 := (neg_pos.mp hwt).le
    have h2 : eps*(A-t)*S.z t/(S.p t)^2≤0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg he hx) hz) (sq_nonneg _)
    have h1 := div_nonneg hx hp.le
    exact ⟨_,by linarith, (S.z_ode t htA).neg⟩
  have hh := endpoint_nonpos (w:=w) (a:=0) (b:=s) hs.1 hw hw0 hlocal
  exact neg_nonpos.mp hh

theorem branch_zder_upper {eps A sigma : ℝ} (he : 0≤eps) (hA : 0≤A)
    (S : ShootingBranch eps A sigma) :
    ∀ s ∈ Ioo (0:ℝ) A,
      (A-s)/S.p s-eps*(A-s)*S.z s/(S.p s)^2≤(A-s)/S.p s := by
  intro s hs
  have hz := branch_z_nonneg he hA S s ⟨hs.1.le,hs.2.le⟩
  have hx := sub_nonneg.mpr hs.2.le
  have h2 : 0≤eps*(A-s)*S.z s/(S.p s)^2 :=
    div_nonneg (mul_nonneg (mul_nonneg he hx) hz) (sq_nonneg _)
  linarith

/-- Factorization and upper bound for the rational plus integrand away
from the departure, for all A≥2 and 1≤x<A. -/
theorem plus_far_gap_integrand {A x : ℝ} (hA : 2≤A) (hx : 1≤x) (hxA : x<A) :
    0<vdpF A-vdpF x ∧ x/(vdpF A-vdpF x)≤2/(3*(A-x))+1/4 := by
  let s : ℝ := A-x
  let B : ℝ := (A^2+A*x+x^2)/3-1
  let D : ℝ := A^2-1
  have hs : 0<s := sub_pos.mpr hxA
  have hA2 : 4≤A^2 := by nlinarith
  have hx2 : 1≤x^2 := by nlinarith
  have hAx : 2≤A*x := by
    have h1 := mul_le_mul_of_nonneg_right hA (by linarith : 0≤x)
    linarith
  have hB : (4:ℝ)/3≤B := by unfold B; linarith
  have hD : 3≤D := by unfold D; linarith
  have hBp : 0<B := by linarith
  have hDp : 0<D := by linarith
  have hgap : vdpF A-vdpF x=s*B := by unfold vdpF s B; ring
  constructor
  · rw [hgap]; exact mul_pos hs hBp
  have hid : x/(s*B) = A/(D*s)+(1-A*s/3)/(D*B) := by
    field_simp [hs.ne',hBp.ne',hDp.ne']
    unfold s B D
    ring
  have h1 : A/(D*s)≤2/(3*s) := by
    apply (div_le_div_iff₀ (mul_pos hDp hs) (by positivity)).2
    have hh : 0≤(A-2)*(2*A+1) := mul_nonneg (by linarith) (by linarith)
    have hh2 : 0≤(2*D-3*A)*s := by
      apply mul_nonneg _ hs.le
      unfold D
      nlinarith
    nlinarith
  have h2 : (1-A*s/3)/(D*B)≤(1:ℝ)/4 := by
    apply (div_le_iff₀ (mul_pos hDp hBp)).2
    have ht : (4:ℝ)≤D*B := by
      have h3 := mul_le_mul_of_nonneg_right hD hBp.le
      linarith
    have hAs : 0≤A*s := mul_nonneg (by linarith) hs.le
    nlinarith
  rw [hgap,hid]
  exact add_le_add h1 h2

/-- On the final interval 0≤x≤1 the positive gap is at least 2/3. -/
theorem plus_late_gap {A x : ℝ} (hA : 2≤A) (hx0 : 0≤x) (hx1 : x≤1) :
    (2:ℝ)/3≤vdpF A-vdpF x := by
  have hAprod : 0≤(A-2)*(A+1)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hA3 : (2:ℝ)/3≤vdpF A := by unfold vdpF; nlinarith
  have hx2 : x^2≤1 := by nlinarith
  have hxprod : x*(x^2/3-1)≤0 :=
    mul_nonpos_of_nonneg_of_nonpos hx0 (by linarith)
  have hx3 : vdpF x≤0 := by unfold vdpF; nlinarith
  linarith

#print axioms plus_speed_gap
#print axioms plus_speed_square
#print axioms branch_z_nonneg
#print axioms plus_far_gap_integrand
#print axioms plus_late_gap

end VdpStrong
