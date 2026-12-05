module

public import StrongCore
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

theorem mono_from_derivative
    {w : ℝ → ℝ} {a b : ℝ} (hw : ContinuousOn w (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d, 0 ≤ d ∧ HasDerivAt w d t) :
    MonotoneOn w (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hw
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨d,_,hder⟩ := hd t ht
    exact hder.differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨d,hle,hder⟩ := hd t ht
    simpa only [hder.deriv] using hle

theorem anti_from_derivative
    {w : ℝ → ℝ} {a b : ℝ} (hw : ContinuousOn w (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d, d ≤ 0 ∧ HasDerivAt w d t) :
    AntitoneOn w (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hw
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨d,_,hder⟩ := hd t ht
    exact hder.differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨d,hle,hder⟩ := hd t ht
    simpa only [hder.deriv] using hle

noncomputable def H (alpha r : ℝ) : ℝ := r^2-alpha*r^3/3

theorem deriv_H (alpha r : ℝ) : HasDerivAt (H alpha) (2*r-alpha*r^2) r := by
  unfold H
  have h2 := hasDerivAt_pow 2 r
  have h3 := ((hasDerivAt_pow 3 r).const_mul alpha).div_const (3:ℝ)
  convert h2.sub h3 using 1
  norm_num
  ring

theorem alpha_mul_le {alpha r : ℝ} (_ha : 0 ≤ alpha) (ha7 : alpha ≤ 1/7)
    (hr : r ∈ Icc (0:ℝ) 5) : alpha*r ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_right ha7 hr.1
  have h2 : (1:ℝ)/7*r ≤ 5/7 := by linarith [hr.2]
  linarith

theorem H_nonneg {alpha r : ℝ} (ha : 0 ≤ alpha) (ha7 : alpha ≤ 1/7)
    (hr : r ∈ Icc (0:ℝ) 5) : 0 ≤ H alpha r := by
  have hh := alpha_mul_le ha ha7 hr
  have hpos : 0 ≤ 1-alpha*r/3 := by linarith
  have hmul := mul_nonneg (sq_nonneg r) hpos
  have hid : H alpha r=r^2*(1-alpha*r/3) := by unfold H; ring
  rw [hid]
  exact hmul

theorem D_nonneg {alpha r : ℝ} (ha : 0 ≤ alpha) (ha7 : alpha ≤ 1/7)
    (hr : r ∈ Icc (0:ℝ) 5) : 0 ≤ 2*r-alpha*r^2 := by
  have hh := alpha_mul_le ha ha7 hr
  have hpos : 0 ≤ 2-alpha*r := by linarith
  have hmul := mul_nonneg hr.1 hpos
  nlinarith

/-- Real analytic speed envelopes used by the M=20 finite grid. The
scaled trajectory itself and its ODE are hypotheses; all three envelope
inequalities are derived with derivative comparison.
-/
theorem fold_speed_envelopes
    {P : ℝ → ℝ} {alpha : ℝ} (ha : 0 ≤ alpha) (ha7 : alpha ≤ 1/7)
    (hcont : ContinuousOn P (Icc (0:ℝ) 5))
    (hpos : ∀ r ∈ Icc (0:ℝ) 5, 0 < P r)
    (h0lo : 37/50 ≤ P 0) (h0hi : P 0 ≤ 3/2)
    (hder : ∀ r ∈ Ioo (0:ℝ) 5,
      HasDerivAt P ((1-alpha*r)/P r+2*r-alpha*r^2) r) :
    ∀ r ∈ Icc (0:ℝ) 5,
      37/50+r^2-r^3/21 ≤ P r ∧
      (37/50:ℝ)^2+2*r-r^2/7 ≤ (P r)^2 ∧
      0 ≤ P r-H alpha r ∧
      (P r-H alpha r)^2 ≤ 9/4+2*r := by
  let G : ℝ → ℝ := fun r => P r-H alpha r
  have hHc : ContinuousOn (H alpha) (Icc (0:ℝ) 5) := by unfold H; fun_prop
  have hGc : ContinuousOn G (Icc (0:ℝ) 5) := hcont.sub hHc
  have hGd : ∀ r ∈ Ioo (0:ℝ) 5,
      HasDerivAt G ((1-alpha*r)/P r) r := by
    intro r hr
    convert (hder r hr).sub (deriv_H alpha r) using 1
    ring
  have hGmono : MonotoneOn G (Icc (0:ℝ) 5) := by
    apply mono_from_derivative hGc
    intro r hr
    have hm : r ∈ Icc (0:ℝ) 5 := ⟨hr.1.le,hr.2.le⟩
    have hn : 0 ≤ 1-alpha*r := by linarith [alpha_mul_le ha ha7 hm]
    exact ⟨(1-alpha*r)/P r,div_nonneg hn (hpos r hm).le,hGd r hr⟩
  have hGzero : G 0=P 0 := by simp [G,H]
  have hGlo : ∀ r ∈ Icc (0:ℝ) 5, 37/50 ≤ G r := by
    intro r hr
    have hh := hGmono (by norm_num : (0:ℝ)∈Icc (0:ℝ) 5) hr hr.1
    rw [hGzero] at hh
    exact h0lo.trans hh

  let W : ℝ → ℝ := fun r => (P r)^2-(2*r-alpha*r^2)
  have hWcont : ContinuousOn W (Icc (0:ℝ) 5) := by
    have hc : ContinuousOn (fun r : ℝ => 2*r-alpha*r^2) (Icc (0:ℝ) 5) := by fun_prop
    exact (hcont.pow 2).sub hc
  have hWd : ∀ r ∈ Ioo (0:ℝ) 5,
      HasDerivAt W (2*P r*(2*r-alpha*r^2)) r := by
    intro r hr
    have hm : r ∈ Icc (0:ℝ) 5 := ⟨hr.1.le,hr.2.le⟩
    have hlin := (hasDerivAt_id r).const_mul (2:ℝ)
    have hp := (hasDerivAt_pow 2 r).const_mul alpha
    have hs : HasDerivAt (fun t : ℝ => 2*t-alpha*t^2) (2-2*alpha*r) r := by
      convert hlin.sub hp using 1
      · funext t
        rfl
      · norm_num
        ring
    convert ((hder r hr).pow 2).sub hs using 1
    norm_num
    field_simp [(hpos r hm).ne']
    ring
  have hWmono : MonotoneOn W (Icc (0:ℝ) 5) := by
    apply mono_from_derivative hWcont
    intro r hr
    have hm : r ∈ Icc (0:ℝ) 5 := ⟨hr.1.le,hr.2.le⟩
    have h2p : 0 ≤ 2*P r := mul_nonneg (by norm_num) (hpos r hm).le
    exact ⟨2*P r*(2*r-alpha*r^2),
      mul_nonneg h2p (D_nonneg ha ha7 hm),hWd r hr⟩

  let Y : ℝ → ℝ := fun r => (G r)^2-2*r
  have hYcont : ContinuousOn Y (Icc (0:ℝ) 5) := by
    have hc : ContinuousOn (fun r : ℝ => 2*r) (Icc (0:ℝ) 5) := by fun_prop
    exact (hGc.pow 2).sub hc
  have hYd : ∀ r ∈ Ioo (0:ℝ) 5,
      HasDerivAt Y (2*(G r*(1-alpha*r)/P r)-2) r := by
    intro r hr
    have hlin := (hasDerivAt_id r).const_mul (2:ℝ)
    convert ((hGd r hr).pow 2).sub hlin using 1
    · funext t
      rfl
    · norm_num
      ring
  have hYanti : AntitoneOn Y (Icc (0:ℝ) 5) := by
    apply anti_from_derivative hYcont
    intro r hr
    have hm : r ∈ Icc (0:ℝ) 5 := ⟨hr.1.le,hr.2.le⟩
    have hG0 : 0 ≤ G r := (by norm_num : (0:ℝ)≤37/50).trans (hGlo r hm)
    have hGP : G r ≤ P r := by
      change P r-H alpha r ≤ P r
      linarith [H_nonneg ha ha7 hm]
    have hx1 : 1-alpha*r ≤ 1 := by
      linarith [mul_nonneg ha hm.1]
    have hmul : G r*(1-alpha*r) ≤ P r := by
      have hh := mul_le_mul_of_nonneg_left hx1 hG0
      linarith
    have hrat : G r*(1-alpha*r)/P r ≤ 1 :=
      (div_le_one (hpos r hm)).2 hmul
    exact ⟨2*(G r*(1-alpha*r)/P r)-2,by linarith,hYd r hr⟩

  intro r hr
  have hr3 : 0 ≤ r^3 := pow_nonneg hr.1 3
  have hr2 : 0 ≤ r^2 := sq_nonneg _
  have hHlow : r^2-r^3/21 ≤ H alpha r := by
    unfold H
    nlinarith [mul_le_mul_of_nonneg_right ha7 hr3]
  have hPlo : 37/50+r^2-r^3/21 ≤ P r := by
    have hh := hGlo r hr
    change 37/50 ≤ P r-H alpha r at hh
    linarith
  have hP0sq : (37/50:ℝ)^2≤(P 0)^2 :=
    (sq_le_sq₀ (by norm_num) (hpos 0 (by norm_num)).le).2 h0lo
  have hWle := hWmono (by norm_num : (0:ℝ)∈Icc (0:ℝ) 5) hr hr.1
  change (P 0)^2-(2*0-alpha*0^2) ≤ (P r)^2-(2*r-alpha*r^2) at hWle
  have hPsq : (37/50:ℝ)^2+2*r-r^2/7≤(P r)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right ha7 hr2]
  have hGnonneg : 0 ≤ G r := (by norm_num : (0:ℝ)≤37/50).trans (hGlo r hr)
  have hP0up : (P 0)^2≤(3/2:ℝ)^2 :=
    (sq_le_sq₀ (hpos 0 (by norm_num)).le (by norm_num)).2 h0hi
  have hYle := hYanti (by norm_num : (0:ℝ)∈Icc (0:ℝ) 5) hr hr.1
  change (G r)^2-2*r≤(G 0)^2-2*0 at hYle
  rw [hGzero] at hYle
  have hGsq : (G r)^2≤9/4+2*r := by nlinarith
  exact ⟨hPlo,hPsq,hGnonneg,hGsq⟩

#print axioms fold_speed_envelopes

end VdpStrong
