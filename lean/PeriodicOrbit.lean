import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false

namespace VdPUnimodality

open Filter Function Set
open scoped Topology

section Gluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {f g : ℝ → E} {l c r : ℝ}

theorem integralCurveOn_piecewise
    (hlc : l ≤ c) (hcr : c ≤ r)
    (hf : IsIntegralCurveOn f (fun _ => F) (Icc l c))
    (hg : IsIntegralCurveOn g (fun _ => F) (Icc c r))
    (heq : f c = g c) :
    IsIntegralCurveOn ((Iic c).piecewise f g) (fun _ => F) (Icc l r) := by
  classical
  let j := (Iic c).piecewise f g
  have left : EqOn j f (Icc l c) := fun x hx => piecewise_eq_of_mem (s := Iic c) _ _ hx.2
  have right : EqOn j g (Icc c r) := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst x
      exact (piecewise_eq_of_mem (s := Iic c) f g (mem_Iic.mpr le_rfl)).trans heq
    · exact piecewise_eq_of_notMem (s := Iic c) f g (not_le.mpr h)
  intro x hx
  change HasDerivWithinAt j (F (j x)) (Icc l r) x
  rcases lt_trichotomy x c with h | h | h
  · have hxc : x ∈ Icc l c := ⟨hx.1, h.le⟩
    have hd := (hf x hxc).congr_of_mem left hxc
    rw [left hxc]
    apply hd.congr_set
    filter_upwards [eventually_lt_nhds h] with u hu
    exact ⟨fun hu' => ⟨hu'.1, hu.le.trans hcr⟩, fun hu' => ⟨hu'.1, hu.le⟩⟩
  · subst x
    have hleft := (hf c ⟨hlc, le_rfl⟩).congr_of_mem left ⟨hlc, le_rfl⟩
    have hright := (hg c ⟨le_rfl, hcr⟩).congr_of_mem right ⟨le_rfl, hcr⟩
    rw [← heq] at hright
    rw [left (show c ∈ Icc l c from ⟨hlc, le_rfl⟩)]
    rw [← Icc_union_Icc_eq_Icc hlc hcr]
    exact hleft.union hright
  · have hxc : x ∈ Icc c r := ⟨h.le, hx.2⟩
    have hd := (hg x hxc).congr_of_mem right hxc
    rw [right hxc]
    apply hd.congr_set
    filter_upwards [eventually_gt_nhds h] with u hu
    exact ⟨fun hu' => ⟨hlc.trans hu.le, hu'.2⟩, fun hu' => ⟨hu.le, hu'.2⟩⟩

private theorem periodicIntegralCurve {e : E} {T : ℝ} (hT : 0 < T)
    (hf : IsIntegralCurveOn f (fun _ => F) (Icc 0 T)) (hf0 : f 0 = e)
    (hfT : f T = e) :
    IsIntegralCurve (fun t => f (toIcoMod hT 0 t)) (fun _ => F) := by
  let γ := fun t => f (toIcoMod hT 0 t)
  have hperiod : Periodic γ T := (toIcoMod_periodic hT 0).comp f
  have hmod (x : ℝ) (hx : x ∈ Ico 0 T) : γ x = f x := by
    unfold γ
    rw [(toIcoMod_eq_self hT).mpr]
    simpa using hx
  have hz : γ 0 = e := (hmod 0 ⟨le_rfl, hT⟩).trans hf0
  have hbase : ∀ x ∈ Ico 0 T, HasDerivAt γ (F (γ x)) x := by
    intro x hx
    rcases hx.1.eq_or_lt with hx0 | hp
    · subst x
      have hleft : HasDerivWithinAt γ (F e) (Icc (-T / 2) 0) 0 := by
        have hD := hf T ⟨hT.le, le_rfl⟩
        rw [hfT] at hD
        have hs : MapsTo (fun t : ℝ => t + T) (Icc (-T / 2) 0) (Icc 0 T) := by
          intro t ht
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hshift : HasDerivWithinAt (fun t => t + T) 1 (Icc (-T / 2) 0) 0 :=
          ((hasDerivAt_id (0 : ℝ)).add_const T).hasDerivWithinAt
        have ht := hD.scomp_of_eq 0 hshift hs (zero_add T).symm
        simp only [one_smul] at ht
        apply ht.congr_of_mem _ (show (0 : ℝ) ∈ Icc (-T / 2) 0 from ⟨by linarith, le_rfl⟩)
        intro t ht
        change γ t = f (t + T)
        rcases ht.2.lt_or_eq with hn | hz0
        · exact (hperiod t).symm.trans (hmod (t + T) ⟨by linarith [ht.1], by linarith⟩)
        · subst t
          simpa [zero_add, hfT] using hz
      have hright : HasDerivWithinAt γ (F e) (Icc 0 (T / 2)) 0 := by
        have hD := hf 0 ⟨le_rfl, hT.le⟩
        rw [hf0] at hD
        exact (hD.mono (Icc_subset_Icc le_rfl (by linarith))).congr_of_mem
          (fun t ht => hmod t ⟨ht.1, by linarith [ht.2]⟩) ⟨le_rfl, by linarith⟩
      rw [hz]
      have hnb : Icc (-T / 2) 0 ∪ Icc 0 (T / 2) ∈ 𝓝 (0 : ℝ) := by
        rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
        exact Icc_mem_nhds (by linarith) (by linarith)
      exact (hleft.union hright).hasDerivAt hnb
    · have hnb : Icc 0 T ∈ 𝓝 x := Icc_mem_nhds hp hx.2
      have hd := (hf x ⟨hx.1, hx.2.le⟩).hasDerivAt hnb
      rw [hmod x hx]
      exact hd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (show x ∈ Ioo 0 T from ⟨hp, hx.2⟩))
          fun t ht => hmod t ⟨ht.1.le, ht.2⟩)
  intro t
  change HasDerivAt γ (F (γ t)) t
  let k := toIcoDiv hT 0 t
  let r := toIcoMod hT 0 t
  have hr : r ∈ Ico 0 T := toIcoMod_mem_Ico' hT t
  have htr : t - k • T = r := self_sub_toIcoDiv_zsmul hT 0 t
  have hd := (hbase r hr).scomp_of_eq t ((hasDerivAt_id t).sub_const (k • T)) htr.symm
  simp only [one_smul] at hd
  have heq : γ r = γ t := by
    rw [← htr]
    exact hperiod.sub_zsmul_eq k
  rw [← heq]
  apply hd.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun x => (hperiod.sub_zsmul_eq (x := x) k).symm

end Gluing

/-- Time-autonomous first-order form of the standard van der Pol equation.
The second state coordinate is the physical velocity. -/
noncomputable def vdpField (μ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, -z.1 - μ * (z.1 ^ 2 - 1) * z.2)

def IsVdpAmplitude (μ a : ℝ) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ, ∃ T > 0,
    IsIntegralCurve γ (fun _ => vdpField μ) ∧ Periodic γ T ∧
    (∃ s t, γ s ≠ γ t) ∧ γ 0 = (a, 0) ∧ ∀ t, (γ t).1 ≤ a

private theorem neg_vdpField (μ : ℝ) (z : ℝ × ℝ) :
    -(vdpField μ z) = vdpField μ (-z) := by
  ext
  · rfl
  · simp [vdpField]
    ring

private theorem reflectedBackward_isIntegralCurveOn {μ u w : ℝ}
    {f : ℝ → ℝ × ℝ}
    (hf : IsIntegralCurveOn f (fun _ => vdpField (-μ)) (Icc 0 w)) :
    IsIntegralCurveOn (fun t => (-(f (u + w - t)).1, (f (u + w - t)).2))
      (fun _ => vdpField μ) (Icc u (u + w)) := by
  intro t ht
  have hmap : MapsTo (fun t : ℝ => u + w - t) (Icc u (u + w)) (Icc 0 w) := by
    intro s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrev : HasDerivAt (fun s : ℝ => u + w - s) (-1) t :=
    (hasDerivAt_id t).const_sub (u + w)
  have hd := (hf (u + w - t) (hmap ht)).scomp t hrev.hasDerivWithinAt hmap
  have dFst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) (f (u+w-t)) :=
    hasFDerivAt_fst
  have dSnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (f (u+w-t)) :=
    hasFDerivAt_snd
  have first := (dFst.comp_hasDerivWithinAt t hd).neg
  have second := dSnd.comp_hasDerivWithinAt t hd
  convert first.prodMk second using 1
  · rfl
  · apply Prod.ext
    · simp [vdpField]
    · simp [vdpField]
      ring

set_option maxHeartbeats 800000 in
/-- A matching pair of right-hand physical shoots yields a global nonconstant
periodic van der Pol orbit with the stated positive amplitude. The second shot
uses the opposite damping sign and is reflected and reversed before joining. -/
theorem matchedArcs_yield_periodicAmplitude {μ a u w : ℝ} {f g : ℝ → ℝ × ℝ}
    (ha : 0 < a) (hu : 0 < u) (hw : 0 < w)
    (hf : IsIntegralCurveOn f (fun _ => vdpField μ) (Icc 0 u))
    (hg : IsIntegralCurveOn g (fun _ => vdpField (-μ)) (Icc 0 w))
    (hf0 : f 0 = (a, 0)) (hg0 : g 0 = (a, 0))
    (hfEnd : (f u).1 = 0) (hgEnd : (g w).1 = 0)
    (hmatch : (f u).2 = (g w).2)
    (hfBound : ∀ t ∈ Icc 0 u, (f t).1 ∈ Icc 0 a)
    (hgBound : ∀ t ∈ Icc 0 w, (g t).1 ∈ Icc 0 a) :
    IsVdpAmplitude μ a := by
  classical
  let h := u + w
  let reverse := fun t => (-(g (h - t)).1, (g (h - t)).2)
  let half := (Iic u).piecewise f reverse
  have hrev : IsIntegralCurveOn reverse (fun _ => vdpField μ) (Icc u h) :=
    reflectedBackward_isIntegralCurveOn hg
  have hmeet : f u = reverse u := by
    have he : h - u = w := by dsimp [h]; ring
    ext
    · simp [reverse, he, hfEnd, hgEnd]
    · simpa [reverse, he] using hmatch
  have huh : u < h := lt_add_of_pos_right u hw
  have h0h := hu.trans huh
  have hhalf : IsIntegralCurveOn half (fun _ => vdpField μ) (Icc 0 h) :=
    integralCurveOn_piecewise hu.le huh.le hf hrev hmeet
  have hhalf0 : half 0 = (a, 0) := (piecewise_eq_of_mem (s := Iic u) _ _ hu.le).trans hf0
  have hhalfh : half h = (-a, 0) := by
    change (Iic u).piecewise f reverse h = (-a, 0)
    rw [piecewise_eq_of_notMem (s := Iic u) f reverse (not_le.mpr huh)]
    simp [reverse, hg0]
  have hbound : ∀ t ∈ Icc 0 h, (half t).1 ∈ Icc (-a) a := by
    intro t ht
    change ((Iic u).piecewise f reverse t).1 ∈ Icc (-a) a
    rcases le_or_gt t u with hb | hb
    · rw [piecewise_eq_of_mem (s := Iic u) f reverse hb]
      have H := hfBound t ⟨ht.1, hb⟩
      exact ⟨by linarith [H.1], H.2⟩
    · rw [piecewise_eq_of_notMem (s := Iic u) f reverse (not_le.mpr hb)]
      have H := hgBound (h - t) ⟨by linarith [ht.2], by dsimp [h]; linarith⟩
      exact ⟨by dsimp [reverse]; linarith [H.2], by dsimp [reverse]; linarith [H.1]⟩
  let full := (Iic h).piecewise half (fun t => -half (t - h))
  have hh2 : h < 2 * h := by linarith
  have hsecond : IsIntegralCurveOn (fun t => -half (t - h)) (fun _ => vdpField μ)
      (Icc h (2 * h)) := by
    intro t ht
    have hm : MapsTo (fun x : ℝ => x - h) (Icc h (2 * h)) (Icc 0 h) := by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hshift : HasDerivWithinAt (fun x => x - h) 1 (Icc h (2 * h)) t :=
      ((hasDerivAt_id t).sub_const h).hasDerivWithinAt
    have hd := (hhalf (t - h) (hm ht)).scomp t hshift hm
    have hn := hd.neg
    change HasDerivWithinAt (fun s => -half (s - h))
      (-(1 • vdpField μ (half (t - h)))) (Icc h (2 * h)) t at hn
    simpa only [one_smul, neg_vdpField] using hn
  have heqHalf : half h = -half (h - h) := by simp [hhalfh, hhalf0]
  have hfull : IsIntegralCurveOn full (fun _ => vdpField μ) (Icc 0 (2 * h)) :=
    integralCurveOn_piecewise h0h.le hh2.le hhalf hsecond heqHalf
  have hfull0 : full 0 = (a, 0) := (piecewise_eq_of_mem (s := Iic h) _ _ h0h.le).trans hhalf0
  have hfullh : full h = (-a, 0) :=
    (piecewise_eq_of_mem (s := Iic h) _ _ (mem_Iic.mpr le_rfl)).trans hhalfh
  have hfullT : full (2 * h) = (a, 0) := by
    have hh : 2 * h - h = h := by ring
    change (Iic h).piecewise half (fun t => -half (t - h)) (2*h) = (a, 0)
    rw [piecewise_eq_of_notMem (s := Iic h) half _ (not_le.mpr hh2), hh, hhalfh]
    simp
  have hT : 0 < 2 * h := h0h.trans hh2
  let γ := fun t => full (toIcoMod hT 0 t)
  have hγ0 : γ 0 = (a, 0) := by
    change full (toIcoMod hT 0 0) = (a, 0)
    rw [toIcoMod_apply_left, hfull0]
  have hγh : γ h = (-a, 0) := by
    change full (toIcoMod hT 0 h) = (-a, 0)
    rw [(toIcoMod_eq_self hT).mpr (by simpa only [zero_add] using (show h ∈ Ico 0 (2 * h) from ⟨h0h.le, hh2⟩))]
    exact hfullh
  refine ⟨γ, 2 * h, hT, periodicIntegralCurve hT hfull hfull0 hfullT,
    (toIcoMod_periodic hT 0).comp full, ⟨0, h, ?_⟩, hγ0, ?_⟩
  · rw [hγ0, hγh]
    intro he
    have he' := congrArg Prod.fst he
    exact (ne_of_gt (show -a < a by linarith)) he'
  · intro t
    let r := toIcoMod hT 0 t
    have hr := toIcoMod_mem_Ico' hT t
    change ((Iic h).piecewise half (fun t => -half (t - h)) r).1 ≤ a
    rcases le_or_gt r h with hb | hb
    · rw [piecewise_eq_of_mem (s := Iic h) half _ hb]
      exact (hbound r ⟨hr.1, hb⟩).2
    · rw [piecewise_eq_of_notMem (s := Iic h) half _ (not_le.mpr hb)]
      have Hb := hbound (r - h) ⟨by linarith, by linarith [hr.2]⟩
      change -(half (r - h)).1 ≤ a
      linarith [Hb.1]

#print axioms matchedArcs_yield_periodicAmplitude

end VdPUnimodality
