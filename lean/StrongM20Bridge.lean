module

public import StrongPreFold
public import StrongGridData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Set

namespace VdpStrong

/-- The entire negative shooting branch satisfies the strict grid lower
bound at its right endpoint, with no separate fold-data assumption.
The singular left endpoint is used only through continuity and its
zero values. -/
theorem scaled_Q_final20
    {P Q : ℝ → ℝ} {alpha a b : ℝ}
    (ha : 0≤alpha) (ha7 : alpha≤1/7)
    (hstart : a < -d20) (hend : 5 < b)
    (hPc : ContinuousOn P (Icc a b)) (hQc : ContinuousOn Q (Icc a b))
    (hP0 : P a=0) (hQ0 : Q a=0)
    (hp : ∀ r ∈ Ioo a b, 0<P r)
    (hx : ∀ r ∈ Ioo a b, 0≤1-alpha*r)
    (hPd : ∀ r ∈ Ioo a b,
      HasDerivAt P ((1-alpha*r)/P r+2*r-alpha*r^2) r)
    (hQd : ∀ r ∈ Ioo a b,
      HasDerivAt Q ((1-alpha*r)*(P r-Q r)/(P r)^2) r) :
    (191:ℝ)/200 < Q b := by
  have hdpos : 0<d20 := by norm_num [d20]
  have ha0 : a<0 := by linarith
  have hb0 : 0<b := by linarith
  have hm := scaled_speed_mono ha hPc hP0 hp hx hPd
  have hQm := scaled_Q_mono ha hPc hQc hP0 hQ0 hp hx hPd hQd
  have hsubPre : Icc (-d20) 0 ⊆ Icc a b :=
    Icc_subset_Icc hstart.le hb0.le
  have hPprepos : ∀ r ∈ Icc (-d20) 0, 0<P r := by
    intro r hr
    exact hp r ⟨hstart.trans_le hr.1,hr.2.trans_lt hb0⟩
  have hPpreder : ∀ r ∈ Ioo (-d20) 0,
      HasDerivAt P ((1-alpha*r)/P r+2*r-alpha*r^2) r := by
    intro r hr
    exact hPd r ⟨hstart.trans hr.1,hr.2.trans hb0⟩
  have hfoldlo := prefold_lower ha (hPc.mono hsubPre)
    (hm.mono hsubPre)
    (fun r hr => hPprepos r ⟨hr.1.le,hr.2.le⟩)
    (hPprepos 0 ⟨by linarith,le_rfl⟩).le hPpreder
  have hfoldlo' : (37:ℝ)/50≤P 0 := by
    norm_num [cFold] at hfoldlo
    linarith
  have hcap : P (-d20)≤N alpha (-d20) := by
    apply scaled_nullcline_barrier ha hstart.le (by linarith)
      (hPc.mono (Icc_subset_Icc le_rfl (by linarith))) hP0
    · intro r hr
      exact hp r ⟨hr.1,hr.2.trans (by linarith)⟩
    · intro r hr
      exact hPd r ⟨hr.1,hr.2.trans (by linarith)⟩
  have hfoldhi : P 0≤3/2 :=
    (prefold_upper ha ha7 (hPc.mono hsubPre) hPprepos hcap hPpreder).le
  have hsubA : Icc a 0 ⊆ Icc a b := Icc_subset_Icc le_rfl hb0.le
  have hQhalf := scaled_Q_half_at_fold ha ha0.le
    (hPc.mono hsubA) (hQc.mono hsubA) hP0 hQ0
    (fun r hr => hp r ⟨hr.1,hr.2.trans hb0⟩)
    (fun r hr => hPd r ⟨hr.1,hr.2.trans hb0⟩)
    (fun r hr => hQd r ⟨hr.1,hr.2.trans hb0⟩)
  have hQfold : (37:ℝ)/100≤Q 0 := by linarith
  have hsubPost : Icc (0:ℝ) 5 ⊆ Icc a b :=
    Icc_subset_Icc ha0.le hend.le
  have hPpostpos : ∀ r ∈ Icc (0:ℝ) 5, 0<P r := by
    intro r hr
    exact hp r ⟨ha0.trans_le hr.1,hr.2.trans_lt hend⟩
  have hgrid := fold_grid20_strict ha ha7 (hPc.mono hsubPost)
    hPpostpos hfoldlo' hfoldhi
    (fun r hr => hPd r ⟨ha0.trans hr.1,hr.2.trans hend⟩)
    (hQc.mono hsubPost) hQfold
    (fun r hr => hQd r ⟨ha0.trans hr.1,hr.2.trans hend⟩)
  exact hgrid.trans_le (hQm ⟨by linarith,hend.le⟩
    ⟨by linarith,le_rfl⟩ hend.le)

/-- A convenient exact bound for the inner scale, valid for μ≥20. -/
theorem alpha_lt_17_125
    {alpha mu : ℝ} (ha : 0<alpha) (hmu : 20≤mu)
    (hrel : alpha^3*mu^2=1) : alpha < 17/125 := by
  have hmu2 : (400:ℝ)≤mu^2 := by nlinarith
  have hcub : alpha^3≤1/400 := by
    have ht := mul_le_mul_of_nonneg_left hmu2 (pow_nonneg ha.le 3)
    rw [hrel] at ht
    linarith
  by_contra! hbad
  have hb : 0≤alpha-(17/125:ℝ) := sub_nonneg.mpr hbad
  have hbr : 0≤alpha^2+alpha*(17/125)+(17/125:ℝ)^2 := by positivity
  have hprod := mul_nonneg hb hbr
  have hcc : (1/400:ℝ)<(17/125:ℝ)^3 := by norm_num
  nlinarith [hprod]

/-- Specialization to the physical strong regime. The interval is exactly
[(1-A)/α,1/α] in the scaled coordinate r=(1−x)/α. -/
theorem scaled_Q_final_mu20
    {P Q : ℝ → ℝ} {alpha mu A : ℝ}
    (ha : 0<alpha) (hmu : 20≤mu) (hrel : alpha^3*mu^2=1)
    (hA : 2≤A)
    (hPc : ContinuousOn P (Icc ((1-A)/alpha) (1/alpha)))
    (hQc : ContinuousOn Q (Icc ((1-A)/alpha) (1/alpha)))
    (hP0 : P ((1-A)/alpha)=0) (hQ0 : Q ((1-A)/alpha)=0)
    (hp : ∀ r ∈ Ioo ((1-A)/alpha) (1/alpha), 0<P r)
    (hPd : ∀ r ∈ Ioo ((1-A)/alpha) (1/alpha),
      HasDerivAt P ((1-alpha*r)/P r+2*r-alpha*r^2) r)
    (hQd : ∀ r ∈ Ioo ((1-A)/alpha) (1/alpha),
      HasDerivAt Q ((1-alpha*r)*(P r-Q r)/(P r)^2) r) :
    (191:ℝ)/200 < Q (1/alpha) := by
  have ha7 : alpha≤1/7 := (alpha_lt_17_125 ha hmu hrel).le.trans
    (by norm_num)
  have hstart : (1-A)/alpha < -d20 := by
    apply (div_lt_iff₀ ha).2
    norm_num [d20]
    linarith
  have hend : (5:ℝ)<1/alpha := by
    apply (lt_div_iff₀ ha).2
    linarith
  have hx : ∀ r ∈ Ioo ((1-A)/alpha) (1/alpha), 0≤1-alpha*r := by
    intro r hr
    have hm := (le_div_iff₀ ha).1 hr.2.le
    linarith [show r*alpha=alpha*r by ring]
  exact scaled_Q_final20 ha.le ha7 hstart hend hPc hQc hP0 hQ0 hp hx hPd hQd

#print axioms scaled_Q_final20
#print axioms alpha_lt_17_125
#print axioms scaled_Q_final_mu20

end VdpStrong
