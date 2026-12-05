import PositiveExtension
import Mathlib.Tactic.Positivity

set_option Elab.async false

namespace VdPUnimodality

open Filter Set Metric
open scoped Topology

noncomputable section

def positionForcing (m a t : ℝ) : ℝ := -2*m*(a^2*(1-t^2)^2-1)*t

theorem positionForcing_continuous (m a : ℝ) : Continuous (positionForcing m a) := by
  unfold positionForcing
  fun_prop

/-- For positive physical damping a small constant normalized speed is a
lower solution, including at the section where the radial term vanishes. -/
theorem forward_lower_speed {m a l u₀ : ℝ} (hm : 0 < m) (hl : 0 < l) (hu : 0 < u₀) :
    ∃ e > 0, e ≤ u₀ ∧ ∀ t ∈ Icc l 1,
      e ≤ positionNumerator t/(t*e)+positionForcing m a t := by
  let f := positionForcing m a
  have hct := positionForcing_continuous m a
  have hf1 : m < f 1 := by
    simp [f,positionForcing]
    linarith
  have hF : ∀ᶠ t in 𝓝 (1:ℝ), m < f t :=
    hct.continuousAt.tendsto.eventually (eventually_gt_nhds hf1)
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp hF
  let θ : ℝ := max 0 (1-δ/2)
  have hθ0 : 0 ≤ θ := le_max_left _ _
  have hθ1 : θ < 1 := max_lt (by norm_num) (by linarith)
  have hθsq := (sq_lt_sq₀ hθ0 (by norm_num : (0:ℝ) ≤ 1)).mpr hθ1
  have hθp : 0 < 1-θ^2 := by linarith
  obtain ⟨x,_,hmax⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_isMaxOn
    ⟨0,le_rfl,by norm_num⟩ hct.abs.continuousOn
  let B := |f x|
  have hB : 0 ≤ B := abs_nonneg _
  let e := min m (min 1 (min u₀ (2*(1-θ^2)/(1+B))))
  have he : 0<e := by unfold e; positivity
  have hmin : e ≤ m ∧ e ≤ 1 ∧ e ≤ u₀ ∧ e ≤ 2*(1-θ^2)/(1+B) := by
    unfold e
    exact ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨e,he,hmin.2.2.1,?_⟩
  intro t ht
  have ht0 : 0<t := hl.trans_le ht.1
  have hts := (sq_le_sq₀ ht0.le (by norm_num : (0:ℝ) ≤ 1)).mpr ht.2
  have htq : 0 ≤ 1-t^2 := by linarith
  have hnum : positionNumerator t/(t*e)=2*(1-t^2)/e := by
    unfold positionNumerator
    field_simp
  rw [hnum]
  change e ≤ 2*(1-t^2)/e+f t
  by_cases h : θ ≤ t
  · have hb : dist t (1:ℝ)<δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      have hb₀ : 1-δ/2 ≤ θ := le_max_right _ _
      linarith
    have hforce : m<f t := hnear (show t ∈ ball (1:ℝ) δ from hb)
    exact hmin.1.trans (hforce.le.trans (le_add_of_nonneg_left (by positivity)))
  · have hs : t^2 ≤ θ^2 := (sq_le_sq₀ ht0.le hθ0).mpr (le_of_not_ge h)
    have hinv : 1+B ≤ 2*(1-t^2)/e := by
      apply (le_div_iff₀ he).mpr
      have heq := (le_div_iff₀ (by positivity : 0 < 1+B)).mp hmin.2.2.2
      linarith
    have hfL : -B ≤ f t := (abs_le.mp (hmax (show t ∈ Icc (0:ℝ) 1 from ⟨ht0.le,ht.2⟩))).1
    linarith [hmin.2.1]

def backward_lower_scaled (m a t : ℝ) : ℝ :=
  (-m)*t^2*(a^2*(1-t^2+t^4/3)-1)

theorem backward_lower_derivative (m a t : ℝ) :
    HasDerivAt (backward_lower_scaled m a) (positionForcing m a t) t := by
  have h₁ := (hasDerivAt_pow 2 t).const_mul (-m)
  have h₂ := (((hasDerivAt_pow 2 t).const_sub (1:ℝ)).fun_add
    ((hasDerivAt_pow 4 t).div_const 3)).const_mul (a^2)
  convert h₁.fun_mul (h₂.sub_const 1) using 1
  · rfl
  · norm_num [positionForcing]
    ring

theorem backward_lower_positive {m a l t : ℝ} (hm : m < 0) (ha : 3 < a^2)
    (hl : 0 < l) (ht : t ∈ Icc l 1) :
    0 < (-m)*l^2*(a^2/3-1) ∧
      (-m)*l^2*(a^2/3-1) ≤ backward_lower_scaled m a t := by
  have ht0 : 0<t := hl.trans_le ht.1
  have hs := (sq_le_sq₀ ht0.le (by norm_num : (0:ℝ) ≤ 1)).mpr ht.2
  have hpoly : (1/3:ℝ) ≤ 1-t^2+t^4/3 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 2-t^2 by linarith)
    nlinarith only [hmul]
  have hc : 0 < a^2/3-1 := by linarith
  have hA := mul_le_mul_of_nonneg_left hpoly (sq_nonneg a)
  have ht2 := (sq_le_sq₀ hl.le ht0.le).mpr ht.1
  have hm0 := neg_pos.mpr hm
  refine ⟨mul_pos (mul_pos hm0 (pow_pos hl _)) hc,?_⟩
  unfold backward_lower_scaled
  have hp : a^2/3-1 ≤ a^2*(1-t^2+t^4/3)-1 := by linarith
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht2 (neg_nonneg.mpr hm.le))
    hp hc.le (mul_nonneg hm0.le (sq_nonneg _))

#print axioms forward_lower_speed
#print axioms backward_lower_derivative
#print axioms backward_lower_positive

end

end VdPUnimodality
