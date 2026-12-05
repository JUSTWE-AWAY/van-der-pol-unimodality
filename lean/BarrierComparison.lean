module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Scalar comparison for the normalized van der Pol shoot. These theorems
do not assume or assert that a particular finite certificate has been checked.
The generic forcing allows both signs and a fixed arbitrary parameter. -/

@[expose] public section

open Set

namespace OdaniCompact

/-- If a continuous function has nonpositive derivative wherever it is
strictly positive, then an initially nonpositive value cannot cross zero.
Differentiability is required only in the open interval. -/
theorem nonpositive_of_deriv_nonpos_when_pos {l r : ℝ} {e : ℝ → ℝ}
    (hcont : ContinuousOn e (Icc l r))
    (hdiff : ∀ t ∈ Ioo l r, DifferentiableAt ℝ e t)
    (hde : ∀ t ∈ Ioo l r, 0 < e t → deriv e t ≤ 0)
    (hstart : e l ≤ 0) : ∀ x ∈ Icc l r, e x ≤ 0 := by
  intro x hx
  by_contra! hpos
  let S : Set ℝ := Icc l x ∩ e ⁻¹' Iic 0
  have hsub : Icc l x ⊆ Icc l r := fun y hy => ⟨hy.1, hy.2.trans hx.2⟩
  have hc : ContinuousOn e (Icc l x) := hcont.mono hsub
  have hS : IsCompact S :=
    hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0
  have hN : S.Nonempty := ⟨l, ⟨le_rfl, hx.1⟩, hstart⟩
  obtain ⟨z, hz⟩ := hS.exists_isGreatest hN
  have hlz : l ≤ z := hz.1.1.1
  have hzx : z ≤ x := hz.1.1.2
  have hez : e z ≤ 0 := hz.1.2
  have hcont2 : ContinuousOn e (Icc z x) :=
    hc.mono (fun y hy => ⟨hlz.trans hy.1, hy.2⟩)
  have hdiff2 : DifferentiableOn ℝ e (interior (Icc z x)) := by
    rw [interior_Icc]
    intro y hy
    exact (hdiff y ⟨lt_of_le_of_lt hlz hy.1, hy.2.trans_le hx.2⟩).differentiableWithinAt
  have hnonpos2 : ∀ y ∈ interior (Icc z x), deriv e y ≤ 0 := by
    rw [interior_Icc]
    intro y hy
    apply hde y ⟨lt_of_le_of_lt hlz hy.1, hy.2.trans_le hx.2⟩
    by_contra! hbad
    have hyS : y ∈ S := ⟨⟨hlz.trans hy.1.le, hy.2.le⟩, hbad⟩
    exact (not_le_of_gt hy.1) (hz.2 hyS)
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc z x) hcont2 hdiff2 hnonpos2
  have hle : e x ≤ e z := ha ⟨le_rfl, hzx⟩ ⟨hzx, le_rfl⟩ hzx
  exact (not_le_of_gt hpos) (hle.trans hez)

/-- Normalized scalar equation away from the turn at `t=0`. -/
noncomputable def shootRhs (b : ℝ → ℝ) (t u : ℝ) : ℝ :=
  (2 * (1 - t^2) / u - u) / t + b t

/-- Polynomial residual when `p` and its derivative are polynomials and the
fixed forcing is `σ * 2 * μ * (a² * (1 - t²)² - 1)`. -/
def shootResidual (b : ℝ → ℝ) (t p dp : ℝ) : ℝ :=
  t*p*dp + p^2 - 2*(1-t^2) - t*p*b t

theorem rhs_antitone_value {b : ℝ → ℝ} {t p u : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hp : 0 < p) (hpu : p ≤ u) :
    shootRhs b t u ≤ shootRhs b t p := by
  have hprod : 0 ≤ t * (1-t) := mul_nonneg ht.le (sub_nonneg.mpr ht1)
  have hnum : 0 ≤ 2*(1-t^2) := by nlinarith
  have hfrac := div_le_div_of_nonneg_left hnum hp hpu
  unfold shootRhs
  exact add_le_add (div_le_div_of_nonneg_right (sub_le_sub hfrac hpu) ht.le) le_rfl

theorem residual_eq_mul {b : ℝ → ℝ} {t p dp : ℝ}
    (ht : 0 < t) (hp : 0 < p) :
    shootResidual b t p dp = t*p*(dp - shootRhs b t p) := by
  unfold shootResidual shootRhs
  field_simp [ne_of_gt ht, ne_of_gt hp]
  ring

theorem rhs_eq_of_residual_zero {b : ℝ → ℝ} {t p dp : ℝ}
    (ht : 0 < t) (hp : 0 < p) (h : shootResidual b t p dp = 0) :
    dp = shootRhs b t p := by
  rw [residual_eq_mul ht hp] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (ne_of_gt (mul_pos ht hp)))

theorem rhs_le_of_residual_nonneg {b : ℝ → ℝ} {t p dp : ℝ}
    (ht : 0 < t) (hp : 0 < p) (h : 0 ≤ shootResidual b t p dp) :
    shootRhs b t p ≤ dp := by
  rw [residual_eq_mul ht hp] at h
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (mul_pos ht hp)).mp h)

theorem rhs_ge_of_residual_nonpos {b : ℝ → ℝ} {t p dp : ℝ}
    (ht : 0 < t) (hp : 0 < p) (h : shootResidual b t p dp ≤ 0) :
    dp ≤ shootRhs b t p := by
  rw [residual_eq_mul ht hp] at h
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (mul_pos ht hp))

/-- A positive continuous polynomial piece with nonnegative residual is an
upper barrier. The left endpoint may be zero, and no derivative at either
endpoint is postulated. Therefore certified adjoining pieces can be joined
using equality of their values at the seams. -/
theorem upper_barrier {l r : ℝ} {b u p du dp : ℝ → ℝ}
    (hl : 0 ≤ l) (hr : r ≤ 1)
    (hcu : ContinuousOn u (Icc l r)) (hcp : ContinuousOn p (Icc l r))
    (hdu : ∀ t ∈ Ioo l r, HasDerivAt u (du t) t)
    (hdp : ∀ t ∈ Ioo l r, HasDerivAt p (dp t) t)
    (hu : ∀ t ∈ Ioo l r, 0 < u t) (hp : ∀ t ∈ Ioo l r, 0 < p t)
    (heq : ∀ t ∈ Ioo l r, shootResidual b t (u t) (du t) = 0)
    (hres : ∀ t ∈ Ioo l r, 0 ≤ shootResidual b t (p t) (dp t))
    (hstart : u l ≤ p l) : ∀ t ∈ Icc l r, u t ≤ p t := by
  have h : ∀ t ∈ Icc l r, u t - p t ≤ 0 := by
    refine nonpositive_of_deriv_nonpos_when_pos (hcu.sub hcp) ?_ ?_ (sub_nonpos.mpr hstart)
    · intro t ht
      exact ((hdu t ht).sub (hdp t ht)).differentiableAt
    · intro t ht hgt
      have hh : HasDerivAt (fun s => u s-p s) (du t-dp t) t :=
        (hdu t ht).sub (hdp t ht)
      rw [hh.deriv]
      have h0 : 0 < t := hl.trans_lt ht.1
      have h1 : t ≤ 1 := ht.2.le.trans hr
      have horder : p t ≤ u t := (sub_pos.mp hgt).le
      have h₁ := rhs_eq_of_residual_zero h0 (hu t ht) (heq t ht)
      have h₂ := rhs_le_of_residual_nonneg h0 (hp t ht) (hres t ht)
      have h₃ := rhs_antitone_value (b := b) h0 h1 (hp t ht) horder
      exact sub_nonpos.mpr (h₁.trans_le (h₃.trans h₂))
  exact fun t ht => sub_nonpos.mp (h t ht)

/-- The corresponding lower barrier theorem for nonpositive residual. -/
theorem lower_barrier {l r : ℝ} {b u p du dp : ℝ → ℝ}
    (hl : 0 ≤ l) (hr : r ≤ 1)
    (hcu : ContinuousOn u (Icc l r)) (hcp : ContinuousOn p (Icc l r))
    (hdu : ∀ t ∈ Ioo l r, HasDerivAt u (du t) t)
    (hdp : ∀ t ∈ Ioo l r, HasDerivAt p (dp t) t)
    (hu : ∀ t ∈ Ioo l r, 0 < u t) (hp : ∀ t ∈ Ioo l r, 0 < p t)
    (heq : ∀ t ∈ Ioo l r, shootResidual b t (u t) (du t) = 0)
    (hres : ∀ t ∈ Ioo l r, shootResidual b t (p t) (dp t) ≤ 0)
    (hstart : p l ≤ u l) : ∀ t ∈ Icc l r, p t ≤ u t := by
  have h : ∀ t ∈ Icc l r, p t - u t ≤ 0 := by
    refine nonpositive_of_deriv_nonpos_when_pos (hcp.sub hcu) ?_ ?_ (sub_nonpos.mpr hstart)
    · intro t ht
      exact ((hdp t ht).sub (hdu t ht)).differentiableAt
    · intro t ht hgt
      have hh : HasDerivAt (fun s => p s-u s) (dp t-du t) t :=
        (hdp t ht).sub (hdu t ht)
      rw [hh.deriv]
      have h0 : 0 < t := hl.trans_lt ht.1
      have h1 : t ≤ 1 := ht.2.le.trans hr
      have horder : u t ≤ p t := (sub_pos.mp hgt).le
      have h₁ := rhs_eq_of_residual_zero h0 (hu t ht) (heq t ht)
      have h₂ := rhs_ge_of_residual_nonpos h0 (hp t ht) (hres t ht)
      have h₃ := rhs_antitone_value (b := b) h0 h1 (hu t ht) horder
      exact sub_nonpos.mpr (h₂.trans (h₃.trans_eq h₁.symm))
  exact fun t ht => sub_nonpos.mp (h t ht)

end OdaniCompact

#print axioms OdaniCompact.nonpositive_of_deriv_nonpos_when_pos
#print axioms OdaniCompact.upper_barrier
#print axioms OdaniCompact.lower_barrier
