module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

@[expose] public section

open Set

namespace VdpStrong

/-- Scalar last-contact comparison. -/
theorem endpoint_nonpos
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
    have hxab : x ∈ Ioo a b := ⟨hpab.1.trans_lt hx.1,hx.2⟩
    apply hd x hxab
    by_contra! hn
    have hxgood : x ∈ good := ⟨⟨hxab.1.le,hxab.2.le⟩,hn⟩
    exact (not_le_of_gt hx.1) (hp.2 hxgood)
  have hanti : AntitoneOn w (Icc p b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc p b)
      (hw.mono (Icc_subset_Icc_left hpab.1))
    · intro x hx
      obtain ⟨d,_,hder⟩ := hdata x hx
      exact hder.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d,hle,hder⟩ := hdata x hx
      simpa only [hder.deriv] using hle
  exact (not_lt_of_ge ((hanti ⟨le_rfl,hpab.2⟩
      ⟨hpab.2,le_rfl⟩ hpab.2).trans hpw)) hb

/-- The reciprocal sensitivity fraction has no interior minimum. Algebraic
proof of the endpoint test used in the rational fold grid. -/
theorem fraction_endpoint
    {l p u q : ℝ} (hl : 0 < l) (hlp : l ≤ p) (hpu : p ≤ u) :
    (l-q)/l^2 ≤ (p-q)/p^2 ∨ (u-q)/u^2 ≤ (p-q)/p^2 := by
  have hp : 0 < p := hl.trans_le hlp
  have hu : 0 < u := hp.trans_le hpu
  have hl2 : 0 < l^2 := by positivity
  have hp2 : 0 < p^2 := by positivity
  have hu2 : 0 < u^2 := by positivity
  by_cases hcase : p ≤ 2*q
  · left
    apply (div_le_div_iff₀ hl2 hp2).2
    have hqhalf : p/2 ≤ q := by linarith
    have h1 := mul_le_mul_of_nonneg_right hqhalf (show 0 ≤ p+l by positivity)
    have h2 : l*p ≤ (p/2)*(p+l) := by
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hlp)]
    have hbr : 0 ≤ q*(p+l)-l*p := by linarith
    have hh := mul_nonneg (sub_nonneg.mpr hlp) hbr
    nlinarith [hh]
  · right
    apply (div_le_div_iff₀ hu2 hp2).2
    have hqhalf : q ≤ p/2 := by linarith
    have h1 := mul_le_mul_of_nonneg_right hqhalf (show 0 ≤ p+u by positivity)
    have h2 : (p/2)*(p+u) ≤ p*u := by
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hpu)]
    have hbr : 0 ≤ p*u-q*(p+u) := by linarith
    have hh := mul_nonneg (sub_nonneg.mpr hpu) hbr
    nlinarith [hh]

/-- A whole affine lower sensitivity cell. P is enclosed pointwise, and
the two endpoint residual inequalities imply the comparison with Q.
This is the real-analysis lemma behind the finite rational verification.
-/
theorem sensitivity_affine_cell
    {P Q : ℝ → ℝ} {alpha r s l u xmin q qnext : ℝ}
    (hrs : r < s) (hl : 0 < l)
    (hX : 0 ≤ xmin) (hq : 0 ≤ q) (hqn : q ≤ qnext) (hqL : qnext ≤ l)
    (hstart : q ≤ Q r) (hQcont : ContinuousOn Q (Icc r s))
    (hP : ∀ t ∈ Ioo r s, l ≤ P t ∧ P t ≤ u)
    (hx : ∀ t ∈ Ioo r s, xmin ≤ 1-alpha*t)
    (hd : ∀ t ∈ Ioo r s,
      HasDerivAt Q ((1-alpha*t)*(P t-Q t)/(P t)^2) t)
    (hlo : (qnext-q)/(s-r) ≤ xmin*((l-qnext)/l^2))
    (hhi : (qnext-q)/(s-r) ≤ xmin*((u-qnext)/u^2)) :
    qnext ≤ Q s := by
  let k : ℝ := (qnext-q)/(s-r)
  let b : ℝ → ℝ := fun t => q+k*(t-r)
  have hh : 0 < s-r := sub_pos.mpr hrs
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr hqn) hh.le
  have hbel : b s=qnext := by
    dsimp [b,k]
    field_simp [hh.ne']
    ring
  have hbc : ContinuousOn b (Icc r s) := by unfold b; fun_prop
  have hstartw : b r-Q r≤0 := by simpa [b] using sub_nonpos.mpr hstart
  have hlocal : ∀ t ∈ Ioo r s, 0 < b t-Q t → ∃ d ≤ 0,
      HasDerivAt (fun y => b y-Q y) d t := by
    intro t ht hw
    have hbt : b t ≤ qnext := by
      rw [←hbel]
      change q+k*(t-r) ≤ q+k*(s-r)
      linarith [mul_le_mul_of_nonneg_left
        (show t-r ≤ s-r by linarith [ht.2]) hk]
    have hQlt : Q t < qnext := (sub_pos.mp hw).trans_le hbt
    obtain ⟨hPl,hPu⟩ := hP t ht
    have hPpos : 0 < P t := hl.trans_le hPl
    have hP2 : 0 ≤ (P t)^2 := sq_nonneg _
    have hqnonneg : 0 ≤ qnext := hq.trans hqn
    have hend := fraction_endpoint (q:=qnext) hl hPl hPu
    have hbase : k ≤ xmin*((P t-qnext)/(P t)^2) := by
      rcases hend with h|h
      · exact hlo.trans (mul_le_mul_of_nonneg_left h hX)
      · exact hhi.trans (mul_le_mul_of_nonneg_left h hX)
    have hfpos : 0 ≤ (P t-qnext)/(P t)^2 :=
      div_nonneg (sub_nonneg.mpr (hqL.trans hPl)) hP2
    have hfrac : (P t-qnext)/(P t)^2 ≤ (P t-Q t)/(P t)^2 :=
      div_le_div_of_nonneg_right (by linarith) hP2
    have hxpos : 0 ≤ 1-alpha*t := hX.trans (hx t ht)
    have hderle : k ≤ (1-alpha*t)*(P t-Q t)/(P t)^2 := by
      calc
        k ≤ xmin*((P t-qnext)/(P t)^2) := hbase
        _ ≤ (1-alpha*t)*((P t-qnext)/(P t)^2) :=
          mul_le_mul_of_nonneg_right (hx t ht) hfpos
        _ ≤ (1-alpha*t)*((P t-Q t)/(P t)^2) :=
          mul_le_mul_of_nonneg_left hfrac hxpos
        _ = _ := by ring
    have hbder : HasDerivAt b k t := by
      have hid : HasDerivAt (fun y : ℝ => y-r) 1 t :=
        (hasDerivAt_id t).sub_const r
      simpa [b] using (hid.const_mul k).const_add q
    exact ⟨k-(1-alpha*t)*(P t-Q t)/(P t)^2,sub_nonpos.mpr hderle,
      hbder.sub (hd t ht)⟩
  have hend : b s-Q s≤0 := endpoint_nonpos
    (w:=fun y => b y-Q y) (a:=r) (b:=s) hrs.le (hbc.sub hQcont) hstartw hlocal
  rw [hbel] at hend
  exact sub_nonpos.mp hend

#print axioms endpoint_nonpos
#print axioms fraction_endpoint
#print axioms sensitivity_affine_cell

end VdpStrong
