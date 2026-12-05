module

public import StrongM20Bridge
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

@[expose] public section

namespace VdpStrong

open Set

/-- Explicit logarithmic numerical comparison using a finite positive
exponential series, rather than floating point. -/
theorem log125_17_lt_two : Real.log (125/17:ℝ)<2 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<125/17)).2
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤2) 8
  have hpoly : (125:ℝ)/17 < ∑ i ∈ Finset.range 8, (2:ℝ)^i/(Nat.factorial i:ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  exact hpoly.trans_le hsum

noncomputable def Lplus (t : ℝ) : ℝ := t*(3-2*Real.log t)

theorem deriv_Lplus {t : ℝ} (ht : 0<t) :
    HasDerivAt Lplus (1-2*Real.log t) t := by
  have hl := ((Real.hasDerivAt_log ht.ne').const_mul (2:ℝ)).const_sub (3:ℝ)
  convert (hasDerivAt_id t).mul hl using 1
  · funext x
    rfl
  · dsimp
    field_simp [ht.ne']
    ring

theorem Lplus_mono {a b : ℝ} (ha : 0<a) (hb : b≤1) (hab : a≤b) :
    Lplus a≤Lplus b := by
  have hc : ContinuousOn Lplus (Icc a b) := by
    intro t ht
    exact (deriv_Lplus (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  have hm : MonotoneOn Lplus (Icc a b) := by
    apply mono_from_derivative hc
    intro t ht
    have ht0 := ha.trans ht.1
    have hlog := Real.log_nonpos ht0.le (ht.2.le.trans hb)
    exact ⟨_,by linarith,deriv_Lplus ht0⟩
  exact hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

/-- The scaled antideparture sensitivity is strictly below the lower
certificate for the other branch. -/
theorem scaled_plus_log_bound {alpha zplus : ℝ}
    (ha : 0<alpha) (haA : alpha≤17/125)
    (hz : zplus<3-2*Real.log alpha) : alpha*zplus < (191:ℝ)/200 := by
  have hmon := Lplus_mono ha (by norm_num : (17:ℝ)/125≤1) haA
  have hab : (17/125:ℝ)⁻¹=125/17 := by norm_num
  have hlog := Real.log_inv (17/125:ℝ)
  rw [hab] at hlog
  have htop : Lplus (17/125) < (191:ℝ)/200 := by
    unfold Lplus
    linarith [log125_17_lt_two]
  have hfirst : alpha*zplus < Lplus alpha := mul_lt_mul_of_pos_left hz ha
  exact (hfirst.trans_le hmon).trans htop

theorem scale_log_identity {alpha mu : ℝ} (ha : 0<alpha) (hm : 0<mu)
    (hrel : alpha^3*mu^2=1) : (4:ℝ)/3*Real.log mu = -2*Real.log alpha := by
  have hl : Real.log (alpha^3*mu^2)=0 := by rw [hrel,Real.log_one]
  rw [Real.log_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hm.ne'),
    Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  linarith

/-- M=20 complete strong-end sign comparison, given the actual scaled
minus shooting equations and the separately established upper bound for
the plus shooting sensitivity. -/
theorem strong20_sensitivity_compare
    {P Q : ℝ → ℝ} {alpha mu A zplus zminus : ℝ}
    (ha : 0<alpha) (hmu : 20≤mu) (hrel : alpha^3*mu^2=1)
    (hA : 2≤A)
    (hPc : ContinuousOn P (Icc ((1-A)/alpha) (1/alpha)))
    (hQc : ContinuousOn Q (Icc ((1-A)/alpha) (1/alpha)))
    (hP0 : P ((1-A)/alpha)=0) (hQ0 : Q ((1-A)/alpha)=0)
    (hp : ∀ r ∈ Ioo ((1-A)/alpha) (1/alpha), 0<P r)
    (hPd : ∀ r ∈ Ioo ((1-A)/alpha) (1/alpha),
      HasDerivAt P ((1-alpha*r)/P r+2*r-alpha*r^2) r)
    (hQd : ∀ r ∈ Ioo ((1-A)/alpha) (1/alpha),
      HasDerivAt Q ((1-alpha*r)*(P r-Q r)/(P r)^2) r)
    (hlink : Q (1/alpha)=alpha*zminus)
    (hplus : zplus < 3+(4/3)*Real.log mu) :
    zplus<zminus := by
  have hQa := scaled_Q_final_mu20 ha hmu hrel hA hPc hQc hP0 hQ0 hp hPd hQd
  rw [hlink] at hQa
  rw [scale_log_identity ha (by linarith : 0<mu) hrel] at hplus
  have hup : zplus<3-2*Real.log alpha := by linarith
  have hpa := scaled_plus_log_bound ha (alpha_lt_17_125 ha hmu hrel).le hup
  exact lt_of_mul_lt_mul_left (hpa.trans hQa) ha.le

/-- Sign of the implicitly differentiated root. Here H_a is its positive
fixed-parameter amplitude derivative; existence and the stated derivative
formula are hypotheses about the original shooting family. -/
theorem derivative_negative_of_compare
    {mu Ha zplus zminus Aprime : ℝ}
    (hmu : 0<mu) (hHa : 0<Ha) (hcmp : zplus<zminus)
    (hformula : Aprime=(2*mu⁻¹^3/Ha)*(zplus-zminus)) : Aprime<0 := by
  rw [hformula]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hcmp)

#print axioms log125_17_lt_two
#print axioms scaled_plus_log_bound
#print axioms scale_log_identity
#print axioms strong20_sensitivity_compare
#print axioms derivative_negative_of_compare

end VdpStrong
