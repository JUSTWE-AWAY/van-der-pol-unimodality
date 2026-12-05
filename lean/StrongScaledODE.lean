module

public import StrongSpeedEnvelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

open Set

namespace VdpStrong

noncomputable def N (alpha r : ℝ) : ℝ := (1-alpha*r)/(-2*r+alpha*r^2)

theorem N_denom_pos {alpha r : ℝ} (ha : 0 ≤ alpha) (hr : r<0) :
    0 < -2*r+alpha*r^2 := by
  linarith [mul_nonneg ha (sq_nonneg r)]

theorem N_pos {alpha r : ℝ} (ha : 0 ≤ alpha) (hr : r<0) :
    0 < N alpha r := by
  unfold N
  exact div_pos (by linarith [mul_nonpos_of_nonneg_of_nonpos ha hr.le])
    (N_denom_pos ha hr)

/-- The scaled pre-fold nullcline is increasing in r<0. -/
theorem N_mono {alpha r t : ℝ} (ha : 0 ≤ alpha) (hrt : r≤t) (ht : t<0) :
    N alpha r ≤ N alpha t := by
  have hr : r<0 := hrt.trans_lt ht
  unfold N
  apply (div_le_div_iff₀ (N_denom_pos ha hr) (N_denom_pos ha ht)).2
  have hsum : 0 ≤ -(r+t) := by linarith
  have hprod : 0 ≤ r*t := mul_nonneg_of_nonpos_of_nonpos hr.le ht.le
  have hbr : 0 ≤ 2-alpha*(r+t)+alpha^2*(r*t) := by
    have h1 := mul_nonneg ha hsum
    have h2 := mul_nonneg (sq_nonneg alpha) hprod
    nlinarith
  have hh := mul_nonneg (sub_nonneg.mpr hrt) hbr
  nlinarith [hh]

/-- Nullcline barrier on the scaled pre-fold interval, using a fixed
endpoint cap and the monotonicity just proved. The singular initial
ODE is never evaluated at its zero-speed endpoint.
-/
theorem scaled_nullcline_barrier
    {alpha a b : ℝ} {P : ℝ → ℝ} (ha : 0 ≤ alpha) (hab : a≤b) (hb : b<0)
    (hc : ContinuousOn P (Icc a b)) (hstart : P a=0)
    (hp : ∀ r ∈ Ioo a b, 0<P r)
    (hd : ∀ r ∈ Ioo a b,
      HasDerivAt P ((1-alpha*r)/P r+2*r-alpha*r^2) r) :
    P b≤N alpha b := by
  let w : ℝ → ℝ := fun r => P r-N alpha b
  have hconst : ContinuousOn (fun _ : ℝ => N alpha b) (Icc a b) :=
    continuous_const.continuousOn
  have hw : ContinuousOn w (Icc a b) := hc.sub hconst
  have hwa : w a≤0 := by
    change P a-N alpha b≤0
    rw [hstart]
    linarith [N_pos ha hb]
  have hlocal : ∀ r ∈ Ioo a b, 0<w r → ∃ d≤0, HasDerivAt w d r := by
    intro r hr hwr
    have hn : r<0 := hr.2.trans hb
    have hP : 0<P r := hp r hr
    have hcap : N alpha r≤P r :=
      (N_mono ha hr.2.le hb).trans (sub_pos.mp hwr).le
    have hD := N_denom_pos ha hn
    have hmul : 1-alpha*r≤P r*(-2*r+alpha*r^2) := by
      unfold N at hcap
      exact (div_le_iff₀ hD).1 hcap
    have hright : (1-alpha*r)/P r≤-2*r+alpha*r^2 :=
      (div_le_iff₀ hP).2 (by simpa [mul_comm] using hmul)
    exact ⟨(1-alpha*r)/P r+2*r-alpha*r^2,by linarith,
      (hd r hr).sub_const (N alpha b)⟩
  have hfinal : w b≤0 := endpoint_nonpos (w:=w) (a:=a) (b:=b) hab hw hwa hlocal
  exact sub_nonpos.mp hfinal

/-- The scaled physical forward speed has nonnegative derivative on the
whole positive half-axis, from its initial zero-speed departure.
-/
theorem scaled_speed_derivative_nonneg
    {alpha a b : ℝ} {P : ℝ → ℝ} (ha : 0≤alpha)
    (hc : ContinuousOn P (Icc a b)) (hstart : P a=0)
    (hp : ∀ r ∈ Ioo a b, 0<P r)
    (hx : ∀ r ∈ Ioo a b, 0≤1-alpha*r)
    (hd : ∀ r ∈ Ioo a b,
      HasDerivAt P ((1-alpha*r)/P r+2*r-alpha*r^2) r) :
    ∀ r ∈ Ioo a b, 0≤(1-alpha*r)/P r+2*r-alpha*r^2 := by
  intro r hr
  have hP := hp r hr
  by_cases hn : r<0
  · have hcap : P r≤N alpha r := by
      apply scaled_nullcline_barrier ha hr.1.le hn
        (hc.mono (Icc_subset_Icc le_rfl hr.2.le)) hstart
      · intro t ht
        exact hp t ⟨ht.1,ht.2.trans hr.2⟩
      · intro t ht
        exact hd t ⟨ht.1,ht.2.trans hr.2⟩
    unfold N at hcap
    have hmul : P r*(-2*r+alpha*r^2)≤1-alpha*r :=
      (le_div_iff₀ (N_denom_pos ha hn)).1 hcap
    have hrat : -2*r+alpha*r^2≤(1-alpha*r)/P r :=
      (le_div_iff₀ hP).2 (by simpa [mul_comm] using hmul)
    linarith
  · have hr0 : 0≤r := le_of_not_gt hn
    have hD : 0≤2*r-alpha*r^2 := by
      have hh := mul_nonneg hr0 (show 0≤2-alpha*r by linarith [hx r hr])
      nlinarith
    linarith [div_nonneg (hx r hr) hP.le]

theorem scaled_speed_mono
    {alpha a b : ℝ} {P : ℝ → ℝ} (ha : 0≤alpha)
    (hc : ContinuousOn P (Icc a b)) (hstart : P a=0)
    (hp : ∀ r ∈ Ioo a b, 0<P r)
    (hx : ∀ r ∈ Ioo a b, 0≤1-alpha*r)
    (hd : ∀ r ∈ Ioo a b,
      HasDerivAt P ((1-alpha*r)/P r+2*r-alpha*r^2) r) :
    MonotoneOn P (Icc a b) := by
  apply mono_from_derivative hc
  intro r hr
  exact ⟨_,scaled_speed_derivative_nonneg ha hc hstart hp hx hd r hr,hd r hr⟩

/-- Q≤P follows by comparison directly from the two scaled ODEs. -/
theorem scaled_Q_le_P
    {alpha a b : ℝ} {P Q : ℝ → ℝ} (ha : 0≤alpha)
    (hPc : ContinuousOn P (Icc a b)) (hQc : ContinuousOn Q (Icc a b))
    (hP0 : P a=0) (hQ0 : Q a=0)
    (hp : ∀ r ∈ Ioo a b, 0<P r)
    (hx : ∀ r ∈ Ioo a b, 0≤1-alpha*r)
    (hPd : ∀ r ∈ Ioo a b,
      HasDerivAt P ((1-alpha*r)/P r+2*r-alpha*r^2) r)
    (hQd : ∀ r ∈ Ioo a b,
      HasDerivAt Q ((1-alpha*r)*(P r-Q r)/(P r)^2) r) :
    ∀ t ∈ Icc a b, Q t≤P t := by
  let w : ℝ → ℝ := fun r => Q r-P r
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hw : ContinuousOn w (Icc a t) := (hQc.sub hPc).mono hsub
  have hw0 : w a≤0 := by change Q a-P a≤0; rw [hQ0,hP0]; norm_num
  have hlocal : ∀ r ∈ Ioo a t, 0<w r → ∃ d≤0, HasDerivAt w d r := by
    intro r hr hwr
    have hrb : r ∈ Ioo a b := ⟨hr.1,hr.2.trans_le ht.2⟩
    have hDq : (1-alpha*r)*(P r-Q r)/(P r)^2≤0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hx r hrb) (sub_neg.mpr (sub_pos.mp hwr)).le)
        (sq_nonneg _)
    have hDp := scaled_speed_derivative_nonneg ha hPc hP0 hp hx hPd r hrb
    exact ⟨_,sub_nonpos.mpr (hDq.trans hDp),(hQd r hrb).sub (hPd r hrb)⟩
  have hh : w t≤0 := endpoint_nonpos (w:=w) (a:=a) (b:=t) ht.1 hw hw0 hlocal
  exact sub_nonpos.mp hh

/-- Q is nondecreasing because the proven comparison gives Q≤P. -/
theorem scaled_Q_mono
    {alpha a b : ℝ} {P Q : ℝ → ℝ} (ha : 0≤alpha)
    (hPc : ContinuousOn P (Icc a b)) (hQc : ContinuousOn Q (Icc a b))
    (hP0 : P a=0) (hQ0 : Q a=0)
    (hp : ∀ r ∈ Ioo a b, 0<P r)
    (hx : ∀ r ∈ Ioo a b, 0≤1-alpha*r)
    (hPd : ∀ r ∈ Ioo a b,
      HasDerivAt P ((1-alpha*r)/P r+2*r-alpha*r^2) r)
    (hQd : ∀ r ∈ Ioo a b,
      HasDerivAt Q ((1-alpha*r)*(P r-Q r)/(P r)^2) r) :
    MonotoneOn Q (Icc a b) := by
  have hcompare := scaled_Q_le_P ha hPc hQc hP0 hQ0 hp hx hPd hQd
  apply mono_from_derivative hQc
  intro r hr
  have hh := hcompare r ⟨hr.1.le,hr.2.le⟩
  exact ⟨_,div_nonneg (mul_nonneg (hx r hr) (sub_nonneg.mpr hh)) (sq_nonneg _),
    hQd r hr⟩

/-- Before the fold, Q≥P/2 by the sign of the linear drift of P−2Q. -/
theorem scaled_Q_half_at_fold
    {alpha a : ℝ} {P Q : ℝ → ℝ} (ha : 0≤alpha) (ha0 : a≤0)
    (hPc : ContinuousOn P (Icc a 0)) (hQc : ContinuousOn Q (Icc a 0))
    (hP0 : P a=0) (hQ0 : Q a=0)
    (hp : ∀ r ∈ Ioo a 0, 0<P r)
    (hPd : ∀ r ∈ Ioo a 0,
      HasDerivAt P ((1-alpha*r)/P r+2*r-alpha*r^2) r)
    (hQd : ∀ r ∈ Ioo a 0,
      HasDerivAt Q ((1-alpha*r)*(P r-Q r)/(P r)^2) r) :
    P 0/2≤Q 0 := by
  let w : ℝ → ℝ := fun r => P r-2*Q r
  have h2Qc : ContinuousOn (fun r => 2*Q r) (Icc a 0) :=
    continuousOn_const.mul hQc
  have hw : ContinuousOn w (Icc a 0) := hPc.sub h2Qc
  have hw0 : w a≤0 := by change P a-2*Q a≤0; rw [hP0,hQ0]; norm_num
  have hlocal : ∀ r ∈ Ioo a 0, 0<w r → ∃ d≤0, HasDerivAt w d r := by
    intro r hr hwr
    have hP := hp r hr
    have hX : 0≤1-alpha*r := by
      linarith [mul_nonpos_of_nonneg_of_nonpos ha hr.2.le]
    have hD : 2*r-alpha*r^2≤0 := by linarith [hr.2,mul_nonneg ha (sq_nonneg r)]
    have hprod : 0≤(1-alpha*r)*(P r-2*Q r) := mul_nonneg hX hwr.le
    have hh : (1-alpha*r)/P r+2*r-alpha*r^2 -
        2*((1-alpha*r)*(P r-Q r)/(P r)^2) =
        -(1-alpha*r)*(P r-2*Q r)/(P r)^2+(2*r-alpha*r^2) := by
      field_simp [hP.ne']
      ring
    have hle : (1-alpha*r)/P r+2*r-alpha*r^2 -
        2*((1-alpha*r)*(P r-Q r)/(P r)^2)≤0 := by
      rw [hh]
      have hneg : -(1-alpha*r)*(P r-2*Q r)/(P r)^2≤0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hX) hwr.le) (sq_nonneg _)
      linarith
    exact ⟨_,hle,(hPd r hr).sub ((hQd r hr).const_mul (2:ℝ))⟩
  have hfinal : w 0≤0 := endpoint_nonpos (w:=w) (a:=a) (b:=0) ha0 hw hw0 hlocal
  change P 0-2*Q 0≤0 at hfinal
  linarith

#print axioms scaled_nullcline_barrier
#print axioms scaled_speed_mono
#print axioms scaled_Q_le_P
#print axioms scaled_Q_mono
#print axioms scaled_Q_half_at_fold

end VdpStrong
