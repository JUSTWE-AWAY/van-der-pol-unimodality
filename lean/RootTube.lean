module

public import TriangleBarriers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Parameter rectangle reduction for the speed barriers, and the
cancellation-preserving midpoint root bracket with a uniform true derivative
bound. The ODE existence and derivative identification are external to
these analytic implications. -/

@[expose] public section

open Set

namespace OdaniUnimodal

noncomputable def shootForcing (t beta mu sigma : ℝ) : ℝ :=
  sigma*2*mu*(beta*(1-t^2)^2-1)

noncomputable def speedResidual (t beta mu sigma u du : ℝ) : ℝ :=
  t*u*du+u^2-2*(1-t^2)-t*u*shootForcing t beta mu sigma

theorem forcing_le_for_adverse_beta {t beta outer mu sigma : ℝ}
    (hmu : 0≤mu) (hbeta : 0≤sigma*(outer-beta)) :
    shootForcing t beta mu sigma≤shootForcing t outer mu sigma := by
  have h := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hmu)
    (mul_nonneg hbeta (sq_nonneg (1-t^2)))
  unfold shootForcing
  nlinarith

theorem speed_residual_upper_rectangle {t beta outer ml mu mh sigma u du : ℝ}
    (ht : 0≤t) (hu : 0≤u) (hmu : 0≤mu) (hlo : ml≤mu) (hhi : mu≤mh)
    (hbeta : 0≤sigma*(outer-beta))
    (hL : 0≤speedResidual t outer ml sigma u du)
    (hR : 0≤speedResidual t outer mh sigma u du) :
    0≤speedResidual t beta mu sigma u du := by
  have h := OdaniCompact.affine_nonneg_of_endpoints hlo hhi
    (a:=t*u*du+u^2-2*(1-t^2)) (b:= -t*u*sigma*2*(outer*(1-t^2)^2-1))
    (by unfold speedResidual shootForcing at hL; nlinarith)
    (by unfold speedResidual shootForcing at hR; nlinarith)
  have hf := forcing_le_for_adverse_beta hmu hbeta (t:=t)
  have hp := mul_nonneg (mul_nonneg ht hu) (sub_nonneg.mpr hf)
  unfold speedResidual shootForcing at *
  nlinarith

theorem speed_residual_lower_rectangle {t beta outer ml mu mh sigma u du : ℝ}
    (ht : 0≤t) (hu : 0≤u) (hmu : 0≤mu) (hlo : ml≤mu) (hhi : mu≤mh)
    (hbeta : 0≤sigma*(beta-outer))
    (hL : speedResidual t outer ml sigma u du≤0)
    (hR : speedResidual t outer mh sigma u du≤0) :
    speedResidual t beta mu sigma u du≤0 := by
  have h := OdaniCompact.affine_nonpos_of_endpoints hlo hhi
    (a:=t*u*du+u^2-2*(1-t^2)) (b:= -t*u*sigma*2*(outer*(1-t^2)^2-1))
    (by unfold speedResidual shootForcing at hL; nlinarith)
    (by unfold speedResidual shootForcing at hR; nlinarith)
  have hf := forcing_le_for_adverse_beta hmu hbeta (t:=t)
  have hp := mul_nonneg (mul_nonneg ht hu) (sub_nonneg.mpr hf)
  unfold speedResidual shootForcing at *
  nlinarith

theorem abs_bounded_by_interval {x lo hi : ℝ} (hl : lo≤x) (hh : x≤hi) :
    |x|≤max |lo| |hi| := by
  apply abs_le.mpr
  constructor
  · have h := le_max_left |lo| |hi|
    linarith [neg_le_abs lo]
  · exact hh.trans ((le_abs_self hi).trans (le_max_right |lo| |hi|))

/-- Standard scalar mean-value estimate on a closed interval, requiring
derivatives only in its interior. -/
theorem abs_difference_le_derivative {l r D : ℝ} {G H : ℝ → ℝ}
    (hc : ContinuousOn G (Icc l r))
    (hder : ∀ t ∈ Ioo l r, HasDerivAt G (H t) t)
    (hbound : ∀ t ∈ Ioo l r, |H t|≤D)
    {x y : ℝ} (hx : x∈Icc l r) (hy : y∈Icc l r) :
    |G y-G x|≤D*|y-x| := by
  have hd : DifferentiableOn ℝ G (interior (Icc l r)) := by
    rw [interior_Icc]
    intro t ht
    exact (hder t ht).differentiableAt.differentiableWithinAt
  have hL : ∀ t∈interior (Icc l r), -D≤deriv G t := by
    rw [interior_Icc]
    intro t ht
    rw [(hder t ht).deriv]
    exact (abs_le.mp (hbound t ht)).1
  have hU : ∀ t∈interior (Icc l r), deriv G t≤D := by
    rw [interior_Icc]
    intro t ht
    rw [(hder t ht).deriv]
    exact (abs_le.mp (hbound t ht)).2
  have hLo := (convex_Icc l r).mul_sub_le_image_sub_of_le_deriv hc hd hL
  have hHi := (convex_Icc l r).image_sub_le_mul_sub_of_deriv_le hc hd hU
  by_cases hxy : x≤y
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact abs_le.mpr ⟨by linarith [hLo x hx y hy hxy], hHi x hx y hy hxy⟩
  · have hyx : y≤x := le_of_lt (lt_of_not_ge hxy)
    have heq : |y-x|=x-y := by rw [abs_of_nonpos (sub_nonpos.mpr hyx)]; ring
    rw [heq]
    exact abs_le.mpr ⟨by linarith [hHi y hy x hx hyx], by linarith [hLo y hy x hx hyx]⟩

/-- Root-bracket signs at an exact midpoint extend to the whole cell using
the actual G_mu enclosure, rather than two independent speed losses. -/
theorem root_tube_from_midpoint {l r mc mu HL HU d L0 U0 : ℝ}
    {Glo Ghi Hlo Hhi : ℝ → ℝ}
    (hcl : ContinuousOn Glo (Icc l r)) (hch : ContinuousOn Ghi (Icc l r))
    (hdl : ∀ t∈Ioo l r, HasDerivAt Glo (Hlo t) t)
    (hdh : ∀ t∈Ioo l r, HasDerivAt Ghi (Hhi t) t)
    (hbl : ∀ t∈Ioo l r, HL≤Hlo t ∧ Hlo t≤HU)
    (hbh : ∀ t∈Ioo l r, HL≤Hhi t ∧ Hhi t≤HU)
    (hmc : mc∈Icc l r) (hmu : mu∈Icc l r) (hdist : |mu-mc|≤d)
    (hLmid : Glo mc≤L0) (hUmid : U0≤Ghi mc)
    (hLgap : L0 + (max |HL| |HU|) * d < 0)
    (hUgap : 0 < U0 - (max |HL| |HU|) * d) :
    Glo mu<0 ∧ 0<Ghi mu := by
  let D : ℝ := max |HL| |HU|
  have hD : 0≤D := (abs_nonneg HL).trans (le_max_left _ _)
  have hlb : ∀ t∈Ioo l r, |Hlo t|≤D := by
    intro t ht; exact abs_bounded_by_interval (hbl t ht).1 (hbl t ht).2
  have hhb : ∀ t∈Ioo l r, |Hhi t|≤D := by
    intro t ht; exact abs_bounded_by_interval (hbh t ht).1 (hbh t ht).2
  have hcap := mul_le_mul_of_nonneg_left hdist hD
  have hlo := (abs_difference_le_derivative hcl hdl hlb hmc hmu).trans hcap
  have hhi := (abs_difference_le_derivative hch hdh hhb hmc hmu).trans hcap
  have h₁ := (abs_le.mp hlo).2
  have h₂ := (abs_le.mp hhi).1
  change L0+D*d<0 at hLgap
  change 0<U0-D*d at hUgap
  constructor <;> linarith

theorem root_inside_of_strictMonoOn {domain : Set ℝ} {G : ℝ→ℝ} {bl bh root : ℝ}
    (hm : StrictMonoOn G domain) (hl : bl∈domain) (hh : bh∈domain) (hr : root∈domain)
    (hgl : G bl<0) (hgh : 0<G bh) (hroot : G root=0) : bl<root ∧ root<bh := by
  constructor
  · by_contra! h
    have hg := hm.monotoneOn hr hl h
    linarith
  · by_contra! h
    have hg := hm.monotoneOn hh hr h
    linarith

end OdaniUnimodal

#print axioms OdaniUnimodal.speed_residual_upper_rectangle
#print axioms OdaniUnimodal.speed_residual_lower_rectangle
#print axioms OdaniUnimodal.abs_difference_le_derivative
#print axioms OdaniUnimodal.root_tube_from_midpoint
#print axioms OdaniUnimodal.root_inside_of_strictMonoOn
