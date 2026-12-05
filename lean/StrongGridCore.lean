module

public import StrongSpeedEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

@[expose] public section

open Set

namespace VdpStrong

/-- All exact real inequalities checked per cell of the M=20 grid.
The P lower is certified by either the linear-drift or squared-speed
envelope. The upper root is certified by its squared inequality.
-/
def CellOK (r s l u q qnext : ℝ) : Prop :=
  0 ≤ r ∧ r < s ∧ s ≤ 5 ∧ 0 < l ∧ l ≤ u ∧
  0 ≤ q ∧ q ≤ qnext ∧ qnext ≤ l ∧
  (l ≤ 37/50+r^2-r^3/21 ∨ l^2 ≤ (37/50:ℝ)^2+2*r-r^2/7) ∧
  s^2 ≤ u ∧ 9/4+2*s ≤ (u-s^2)^2 ∧
  (qnext-q)/(s-r) ≤ (1-s/7)*((l-qnext)/l^2) ∧
  (qnext-q)/(s-r) ≤ (1-s/7)*((u-qnext)/u^2)

theorem H_monotone {alpha : ℝ} (ha : 0 ≤ alpha) (ha7 : alpha ≤ 1/7) :
    MonotoneOn (H alpha) (Icc (0:ℝ) 5) := by
  have hc : ContinuousOn (H alpha) (Icc (0:ℝ) 5) := by unfold H; fun_prop
  apply mono_from_derivative hc
  intro x hx
  exact ⟨2*x-alpha*x^2,D_nonneg ha ha7 ⟨hx.1.le,hx.2.le⟩,deriv_H alpha x⟩

theorem lower_drift_mono {r t : ℝ}
    (hr : r ∈ Icc (0:ℝ) 5) (ht : t ∈ Icc (0:ℝ) 5) (hrt : r≤t) :
    37/50+r^2-r^3/21 ≤ 37/50+t^2-t^3/21 := by
  have hh := H_monotone (alpha:=1/7) (by norm_num) le_rfl hr ht hrt
  unfold H at hh
  linarith

theorem lower_square_mono {r t : ℝ}
    (hr : r ∈ Icc (0:ℝ) 5) (ht : t ∈ Icc (0:ℝ) 5) (hrt : r≤t) :
    (37/50:ℝ)^2+2*r-r^2/7 ≤ (37/50:ℝ)^2+2*t-t^2/7 := by
  have hbr : 0 ≤ 2-(t+r)/7 := by linarith [hr.2,ht.2]
  have hp := mul_nonneg (sub_nonneg.mpr hrt) hbr
  nlinarith

/-- The algebraic cell bounds follow from the analytic global P
envelopes, with no assumption of polynomial P. -/
theorem cell_P_bound
    {P : ℝ → ℝ} {alpha r s l u : ℝ}
    (ha : 0 ≤ alpha) (hr0 : 0 ≤ r) (hrs : r < s) (hs5 : s ≤ 5)
    (hl : 0 < l)
    (hLow : l ≤ 37/50+r^2-r^3/21 ∨ l^2≤(37/50:ℝ)^2+2*r-r^2/7)
    (hUp0 : s^2 ≤ u) (hUp2 : 9/4+2*s ≤ (u-s^2)^2)
    (hpos : ∀ t ∈ Icc (0:ℝ) 5, 0 < P t)
    (henv : ∀ t ∈ Icc (0:ℝ) 5,
       37/50+t^2-t^3/21 ≤ P t ∧
       (37/50:ℝ)^2+2*t-t^2/7 ≤ (P t)^2 ∧
       0 ≤ P t-H alpha t ∧
       (P t-H alpha t)^2 ≤ 9/4+2*t) :
    ∀ t ∈ Ioo r s, l ≤ P t ∧ P t ≤ u := by
  intro t ht
  have hrm : r ∈ Icc (0:ℝ) 5 := ⟨hr0,hrs.le.trans hs5⟩
  have htm : t ∈ Icc (0:ℝ) 5 := ⟨hr0.trans ht.1.le,ht.2.le.trans hs5⟩
  obtain ⟨hp1,hp2,hg0,hg2⟩ := henv t htm
  constructor
  · rcases hLow with ha1|ha2
    · exact ha1.trans ((lower_drift_mono hrm htm ht.1.le).trans hp1)
    · have hsq : l^2≤(P t)^2 :=
        ha2.trans ((lower_square_mono hrm htm ht.1.le).trans hp2)
      exact (sq_le_sq₀ hl.le (hpos t htm).le).1 hsq
  · have hs0 : 0 ≤ s := hr0.trans hrs.le
    have hsqt : t^2≤s^2 := (sq_le_sq₀ htm.1 hs0).2 ht.2.le
    have hgt2 : (P t-H alpha t)^2≤(u-s^2)^2 := by linarith [ht.2]
    have hgt : P t-H alpha t≤u-s^2 :=
      (sq_le_sq₀ hg0 (sub_nonneg.mpr hUp0)).1 hgt2
    have hHup : H alpha t≤t^2 := by
      unfold H
      have hh : 0≤alpha*t^3 := mul_nonneg ha (pow_nonneg htm.1 3)
      linarith
    linarith

/-- Propagate one exact, certified cell of the scaled fold grid. -/
theorem propagate_cell
    {P Q : ℝ → ℝ} {alpha r s l u q qnext : ℝ}
    (ha : 0 ≤ alpha) (ha7 : alpha ≤ 1/7)
    (hPpos : ∀ t ∈ Icc (0:ℝ) 5, 0 < P t)
    (henv : ∀ t ∈ Icc (0:ℝ) 5,
       37/50+t^2-t^3/21 ≤ P t ∧
       (37/50:ℝ)^2+2*t-t^2/7 ≤ (P t)^2 ∧
       0 ≤ P t-H alpha t ∧
       (P t-H alpha t)^2 ≤ 9/4+2*t)
    (hQcont : ContinuousOn Q (Icc (0:ℝ) 5))
    (hQder : ∀ t ∈ Ioo (0:ℝ) 5,
      HasDerivAt Q ((1-alpha*t)*(P t-Q t)/(P t)^2) t)
    (hc : CellOK r s l u q qnext) (hstart : q ≤ Q r) :
    qnext ≤ Q s := by
  rcases hc with ⟨hr0,hrs,hs5,hl,_,hq,hqn,hqL,hLow,hUp0,hUp2,hlo,hhi⟩
  have hPbound := cell_P_bound ha hr0 hrs hs5 hl hLow hUp0 hUp2 hPpos henv
  have hx0 : 0 ≤ 1-s/7 := by linarith
  have hsub : Icc r s ⊆ Icc (0:ℝ) 5 := Icc_subset_Icc hr0 hs5
  have hx : ∀ t ∈ Ioo r s, 1-s/7 ≤ 1-alpha*t := by
    intro t ht
    have ht0 : 0 ≤ t := hr0.trans ht.1.le
    have hh := mul_le_mul_of_nonneg_right ha7 ht0
    linarith [ht.2]
  have hder : ∀ t ∈ Ioo r s,
      HasDerivAt Q ((1-alpha*t)*(P t-Q t)/(P t)^2) t := by
    intro t ht
    exact hQder t ⟨hr0.trans_lt ht.1,ht.2.trans_le hs5⟩
  exact sensitivity_affine_cell hrs hl hx0 hq hqn hqL hstart
    (hQcont.mono hsub) hPbound hx hder hlo hhi

#print axioms cell_P_bound
#print axioms propagate_cell

end VdpStrong
