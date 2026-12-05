import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set

namespace Odani

/-- A continuous scalar function initially below zero cannot cross upward if
its derivative is nonpositive wherever it is positive. -/
theorem endpoint_nonpos_of_deriv_nonpos_when_pos
    {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Icc a b)) (ha : w a ≤ 0)
    (hd : ∀ t ∈ Ioo a b, 0 < w t → ∃ d ≤ 0, HasDerivAt w d t) :
    w b ≤ 0 := by
  by_contra! hb
  let good : Set ℝ := Icc a b ∩ w ⁻¹' Iic 0
  have hclosed : IsClosed good :=
    hw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcompact : IsCompact good :=
    isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨p, hp⟩ := hcompact.exists_isGreatest ⟨a, ⟨⟨le_rfl, hab⟩, ha⟩⟩
  have hpab : p ∈ Icc a b := hp.1.1
  have hpw : w p ≤ 0 := hp.1.2
  have hdata : ∀ x ∈ interior (Icc p b), ∃ d ≤ 0, HasDerivAt w d x := by
    intro x hx
    rw [interior_Icc] at hx
    have hxab : x ∈ Ioo a b := ⟨hpab.1.trans_lt hx.1, hx.2⟩
    apply hd x hxab
    by_contra! hn
    have hxgood : x ∈ good := ⟨⟨hxab.1.le, hxab.2.le⟩, hn⟩
    exact (not_le_of_gt hx.1) (hp.2 hxgood)
  have hanti : AntitoneOn w (Icc p b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc p b)
      (hw.mono (Icc_subset_Icc_left hpab.1))
    · intro x hx
      obtain ⟨d, _, hdiff⟩ := hdata x hx
      exact hdiff.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d, hle, hdiff⟩ := hdata x hx
      simpa only [hdiff.deriv] using hle
  exact (not_lt_of_ge ((hanti ⟨le_rfl, hpab.2⟩ ⟨hpab.2, le_rfl⟩ hpab.2).trans hpw)) hb

/-- A nonnegative envelope with larger forcing bounds a solution of a scalar
linear drift equation with nonnegative damping, on a closed time interval. -/
theorem drift_le_envelope
    {w envelope damping forcing slope : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw : ContinuousOn w (Icc a b))
    (he : ContinuousOn envelope (Icc a b))
    (he_nonneg : ∀ t ∈ Ioo a b, 0 ≤ envelope t)
    (ha : w a ≤ envelope a)
    (hwd : ∀ t ∈ Ioo a b, HasDerivAt w (-damping t * w t + forcing t) t)
    (hed : ∀ t ∈ Ioo a b, HasDerivAt envelope (slope t) t)
    (hdamping : ∀ t ∈ Ioo a b, 0 ≤ damping t)
    (hforcing : ∀ t ∈ Ioo a b, forcing t ≤ slope t) :
    w b ≤ envelope b := by
  apply sub_nonpos.mp
  apply endpoint_nonpos_of_deriv_nonpos_when_pos hab (hw.sub he) (sub_nonpos.mpr ha)
  intro t ht hpositive
  have hwt : 0 ≤ w t := (he_nonneg t ht).trans (sub_pos.mp hpositive).le
  refine ⟨-damping t * w t + forcing t - slope t, ?_, (hwd t ht).sub (hed t ht)⟩
  have hdw := mul_nonneg (hdamping t ht) hwt
  linarith [hforcing t ht]

/-- The error in one rational-polynomial shooting cell is bounded by its
incoming error plus cell width times a uniform forcing bound. -/
theorem drift_abs_le_of_uniform_forcing
    {w damping forcing : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K)
    (hw : ContinuousOn w (Icc a b))
    (hwd : ∀ t ∈ Ioo a b, HasDerivAt w (-damping t * w t + forcing t) t)
    (hdamping : ∀ t ∈ Ioo a b, 0 ≤ damping t)
    (hforcing : ∀ t ∈ Ioo a b, |forcing t| ≤ K) :
    |w b| ≤ |w a| + K * (b - a) := by
  let env : ℝ → ℝ := fun t => |w a| + K * (t - a)
  have henv : ContinuousOn env (Icc a b) := by
    unfold env
    fun_prop
  have henvpos : ∀ t ∈ Ioo a b, 0 ≤ env t := by
    intro t ht
    exact add_nonneg (abs_nonneg _) (mul_nonneg hK (sub_nonneg.mpr ht.1.le))
  have henvderiv : ∀ t ∈ Ioo a b, HasDerivAt env K t := by
    intro t _
    have hid : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const a
    simpa [env] using (hid.const_mul K).const_add |w a|
  have hpos : w b ≤ env b :=
    drift_le_envelope hab hw henv henvpos (by simpa [env] using le_abs_self (w a))
      hwd henvderiv hdamping fun t ht => (abs_le.mp (hforcing t ht)).2
  have hneg : -w b ≤ env b :=
    drift_le_envelope (w := fun t => -w t) (forcing := fun t => -forcing t)
      hab hw.neg henv henvpos (by simpa [env] using neg_le_abs (w a))
      (by
        intro t ht
        convert (hwd t ht).neg using 1
        ring)
      henvderiv hdamping fun t ht => neg_le.mp (abs_le.mp (hforcing t ht)).1
  exact abs_le.mpr ⟨neg_le.mp hneg, hpos⟩

/-- The normalized equation gives a linear damped drift for the weighted
difference between the true shoot and a polynomial candidate. -/
theorem normalized_weighted_error_derivative
    {u p : ℝ → ℝ} {t k dp : ℝ}
    (ht : 0 < t) (hu : 0 < u t) (hp : 0 < p t)
    (hud : HasDerivAt u (((2 * (1 - t^2) / u t - u t) / t) + k) t)
    (hpd : HasDerivAt p dp t) :
    HasDerivAt (fun s => s * (u s - p s))
      (-(2 * (1 - t^2) / (t * u t * p t)) * (t * (u t - p t)) -
       (t * p t * dp + (p t)^2 - 2 * (1 - t^2) - k * t * p t) / p t) t := by
  convert (hasDerivAt_id t).mul (hud.sub hpd) using 1
  · rfl
  · simp only [Pi.sub_apply, id_eq, one_mul]
    field_simp [ht.ne', hu.ne', hp.ne']
    ring

#print axioms endpoint_nonpos_of_deriv_nonpos_when_pos
#print axioms drift_abs_le_of_uniform_forcing
#print axioms normalized_weighted_error_derivative

end Odani

