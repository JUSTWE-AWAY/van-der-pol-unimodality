import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Order.Compact

/-!
The real-analysis part of the unimodality argument. The function `H` is the
parameter sensitivity evaluated at the shooting root. Only its signs on the flanks
and its strictly upward derivative at zeros in the middle interval are needed.
-/

namespace VdPUnimodality

open Filter Set
open scoped Topology

private theorem local_upward_sign {H : ℝ → ℝ} {x : ℝ}
    (hd : 0 < deriv H x) (hx : H x = 0) :
    ∃ ε > 0, ∀ y, dist y x < ε →
      (y < x → H y < 0) ∧ (x < y → 0 < H y) := by
  obtain ⟨ε, hε, hsign⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_sign_eq_of_deriv_pos hd hx)
  refine ⟨ε, hε, fun y hy => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have he := hsign hy
    rw [sign_neg (sub_neg.mpr h)] at he
    exact sign_eq_neg_one_iff.mp he
  · have he := hsign hy
    rw [sign_pos (sub_pos.mpr h)] at he
    exact sign_eq_one_iff.mp he

private theorem nearby_right {x y ε : ℝ} (h : x < y) (hε : 0 < ε) :
    ∃ z, x < z ∧ z < y ∧ dist z x < ε := by
  obtain ⟨z, hxz, hz⟩ := exists_between (lt_min h (lt_add_of_pos_right x hε))
  have hz' := lt_min_iff.mp hz
  exact ⟨z, hxz, hz'.1, by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxz)]; linarith [hz'.2]⟩

private theorem nearby_left {x y ε : ℝ} (h : x < y) (hε : 0 < ε) :
    ∃ z, x < z ∧ z < y ∧ dist z y < ε := by
  obtain ⟨z, hz, hzy⟩ := exists_between (max_lt h (sub_lt_self y hε))
  have hz' := max_lt_iff.mp hz
  exact ⟨z, hz'.1, hzy, by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hzy)]; linarith [hz'.2]⟩

/-- A continuous function that crosses upward at every zero can have at most one
zero in a closed interval. Extremal zeros are taken inside a compact subinterval. -/
theorem zero_unique_of_upward {H : ℝ → ℝ} {l r : ℝ}
    (hc : ContinuousOn H (Icc l r))
    (hu : ∀ x ∈ Icc l r, H x = 0 → 0 < deriv H x)
    {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r)
    (hx0 : H x = 0) (hy0 : H y = 0) :
    x = y := by
  have not_lt : ∀ {a b : ℝ}, a ∈ Icc l r → b ∈ Icc l r →
      H a = 0 → H b = 0 → ¬ a < b := by
    intro a b ha hb ha0 hb0 hab
    obtain ⟨ε, hε, hlocal⟩ := local_upward_sign (hu a ha ha0) ha0
    obtain ⟨p, hap, hpb, hpa⟩ := nearby_right hab hε
    have hp : 0 < H p := (hlocal p hpa).2 hap
    have hsub : Icc p b ⊆ Icc l r := Icc_subset_Icc (ha.1.trans hap.le) hb.2
    let zeros := Icc p b ∩ H ⁻¹' {0}
    have hk : IsCompact zeros :=
      (isCompact_Icc : IsCompact (Icc p b)).of_isClosed_subset
        ((hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        inter_subset_left
    have hnonempty : zeros.Nonempty := ⟨b, ⟨hpb.le, le_rfl⟩, hb0⟩
    obtain ⟨q, hq, hleast⟩ := hk.exists_isLeast hnonempty
    have hq0 : H q = 0 := hq.2
    have hpq : p < q := lt_of_le_of_ne hq.1.1 fun h => hp.ne' (h ▸ hq0)
    obtain ⟨δ, hδ, hlocalq⟩ := local_upward_sign (hu q (hsub hq.1) hq0) hq0
    obtain ⟨z, hpz, hzq, hzδ⟩ := nearby_left hpq hδ
    have hz : H z < 0 := (hlocalq z hzδ).1 hzq
    have hshort : Icc p z ⊆ Icc p b := Icc_subset_Icc le_rfl (hzq.le.trans hq.1.2)
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hpz.le
      (hc.mono (hshort.trans hsub)) (show (0 : ℝ) ∈ Icc (H z) (H p) from ⟨hz.le, hp.le⟩)
    have hqw := hleast (show w ∈ zeros from ⟨hshort hw, hw0⟩)
    exact (not_lt_of_ge hqw) (hw.2.trans_lt hzq)
  exact le_antisymm (le_of_not_gt (not_lt hy hx hy0 hx0))
    (le_of_not_gt (not_lt hx hy hx0 hy0))

/-- Strict endpoint signs and upward crossing at every zero give exactly one zero
and its sign pattern on the whole closed interval. -/
theorem one_upward_crossing {H : ℝ → ℝ} {l r : ℝ}
    (hlr : l < r) (hc : ContinuousOn H (Icc l r))
    (hl : H l < 0) (hr : 0 < H r)
    (hu : ∀ x ∈ Icc l r, H x = 0 → 0 < deriv H x) :
    ∃ peak ∈ Ioo l r, H peak = 0 ∧
      (∀ x ∈ Ico l peak, H x < 0) ∧ (∀ x ∈ Ioc peak r, 0 < H x) := by
  obtain ⟨peak, hp, hp0⟩ := intermediate_value_Icc hlr.le hc
    (show (0 : ℝ) ∈ Icc (H l) (H r) from ⟨hl.le, hr.le⟩)
  have hp' : peak ∈ Ioo l r :=
    ⟨lt_of_le_of_ne hp.1 (fun h => hl.ne (h ▸ hp0)),
     lt_of_le_of_ne hp.2 (fun h => hr.ne' (h ▸ hp0))⟩
  refine ⟨peak, hp', hp0, ?_, ?_⟩
  · intro x hx
    by_contra! hx0
    have hsub : Icc l x ⊆ Icc l r := Icc_subset_Icc le_rfl (hx.2.le.trans hp.2)
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hx.1 (hc.mono hsub)
      (show (0 : ℝ) ∈ Icc (H l) (H x) from ⟨hl.le, hx0⟩)
    have hEq := zero_unique_of_upward hc hu (hsub hz) hp hz0 hp0
    exact (ne_of_lt (hz.2.trans_lt hx.2)) hEq
  · intro x hx
    by_contra! hx0
    have hsub : Icc x r ⊆ Icc l r := Icc_subset_Icc (hp.1.trans hx.1.le) le_rfl
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hx.2 (hc.mono hsub)
      (show (0 : ℝ) ∈ Icc (H x) (H r) from ⟨hx0, hr.le⟩)
    have hEq := zero_unique_of_upward hc hu hp (hsub hz) hp0 hz0
    exact (ne_of_lt (hx.1.trans_le hz.1)) hEq

/-- Strict unimodality on the positive axis with the open flanks in the question. -/
def IsPositivePeak (A : ℝ → ℝ) (peak : ℝ) : Prop :=
  0 < peak ∧ StrictMonoOn A (Ioo 0 peak) ∧ StrictAntiOn A (Ioi peak)

theorem positivePeak_unique {A : ℝ → ℝ} {p q : ℝ}
    (hp : IsPositivePeak A p) (hq : IsPositivePeak A q) : p = q := by
  have exclude : ∀ {a b : ℝ}, IsPositivePeak A a → IsPositivePeak A b → ¬ a < b := by
    intro a b ha hb hab
    obtain ⟨y, hay, hyb⟩ := exists_between hab
    obtain ⟨x, hax, hxy⟩ := exists_between hay
    have hba := ha.2.2 hax hay hxy
    have hab' := hb.2.1 ⟨ha.1.trans hax, hxy.trans hyb⟩ ⟨ha.1.trans hay, hyb⟩ hxy
    exact (not_lt_of_ge hab'.le) hba
  exact le_antisymm (le_of_not_gt (exclude hq hp)) (le_of_not_gt (exclude hp hq))

/-- The sign-and-transversality criterion for an amplitude defined by a shooting
root. `d x` is the positive amplitude partial of the mismatch at the root. -/
theorem strictUnimodality_of_sensitivity {A H d : ℝ → ℝ} {l r : ℝ}
    (hl0 : 0 < l) (hlr : l < r)
    (hH : ContinuousOn H (Icc l r))
    (hleft : ∀ x ∈ Ioc 0 l, H x < 0)
    (hright : ∀ x ∈ Ici r, 0 < H x)
    (hup : ∀ x ∈ Icc l r, H x = 0 → 0 < deriv H x)
    (hA : ∀ x > 0, HasDerivAt A (-H x / d x) x)
    (hd : ∀ x > 0, 0 < d x) :
    ∃ peak ∈ Ioo l r, deriv A peak = 0 ∧
      StrictMonoOn A (Ioc 0 peak) ∧ StrictAntiOn A (Ici peak) ∧
      IsPositivePeak A peak ∧ ∀ x, IsPositivePeak A x → x = peak := by
  obtain ⟨p, hp, hp0, hpre, hpost⟩ :=
    one_upward_crossing hlr hH (hleft l ⟨hl0, le_rfl⟩) (hright r (mem_Ici.mpr le_rfl)) hup
  have hp0' := hl0.trans hp.1
  have hc : ContinuousOn A (Ioi 0) := fun x hx => (hA x hx).continuousAt.continuousWithinAt
  have inc : StrictMonoOn A (Ioc 0 p) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 p) (hc.mono fun x hx => hx.1)
    rw [interior_Ioc]
    intro x hx
    rw [(hA x hx.1).deriv]
    refine div_pos (neg_pos.mpr ?_) (hd x hx.1)
    rcases le_or_gt x l with h | h
    · exact hleft x ⟨hx.1, h⟩
    · exact hpre x ⟨h.le, hx.2⟩
  have dec : StrictAntiOn A (Ici p) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici p) (hc.mono fun x hx => hp0'.trans_le hx)
    rw [interior_Ici]
    intro x hx
    have hx0 := hp0'.trans hx
    rw [(hA x hx0).deriv]
    refine div_neg_of_neg_of_pos (neg_neg_of_pos ?_) (hd x hx0)
    rcases le_or_gt r x with h | h
    · exact hright x h
    · exact hpost x ⟨hx, h.le⟩
  have hPeak : IsPositivePeak A p :=
    ⟨hp0', inc.mono (fun x hx => ⟨hx.1, hx.2.le⟩),
     dec.mono (fun x hx => mem_Ici.mpr (mem_Ioi.mp hx).le)⟩
  exact ⟨p, hp, by simp [(hA p hp0').deriv, hp0], inc, dec, hPeak,
    fun _ hx => positivePeak_unique hx hPeak⟩

#print axioms zero_unique_of_upward
#print axioms one_upward_crossing
#print axioms positivePeak_unique
#print axioms strictUnimodality_of_sensitivity

end VdPUnimodality
