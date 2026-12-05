import PeriodicOrbit
import StrongSpeedEnvelope
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic.FunProp

set_option Elab.async false

namespace VdPUnimodality

open Set Filter Metric
open scoped Topology ContDiff

/-- View damping as a constant state so the Picard–Lindelöf flow depends
continuously on the damping and on the two physical coordinates together. -/
noncomputable def parameterField (q : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  (0, vdpField q.1 q.2)

theorem parameterField_smooth : ContDiff ℝ ω parameterField := by
  unfold parameterField vdpField
  fun_prop

theorem joint_local_flow (q₀ : ℝ × (ℝ × ℝ)) :
    ∃ (r e : ℝ), 0 < r ∧ 0 < e ∧
      ∃ F : (ℝ × (ℝ × ℝ)) × ℝ → ℝ × (ℝ × ℝ),
        ContinuousOn F (closedBall q₀ r ×ˢ Icc (-e) e) ∧
        (∀ q ∈ closedBall q₀ r, F (q,0) = q) ∧
        (∀ q ∈ closedBall q₀ r, ∀ t ∈ Icc (-e) e, (F (q,t)).1 = q.1) ∧
        (∀ q ∈ closedBall q₀ r, ∀ t ∈ Ioo (-e) e,
          HasDerivAt (fun s => (F (q,s)).2) (vdpField q.1 (F (q,t)).2) t) := by
  have h := (parameterField_smooth.of_le (show (1 : ℕ∞ω) ≤ ω from le_top)).contDiffAt (x := q₀)
  obtain ⟨e, he, _, r, _, _, hr, hf⟩ := IsPicardLindelof.of_contDiffAt_one h
  obtain ⟨F, hF, hcont⟩ := (hf 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hF' : ∀ q ∈ closedBall q₀ (r : ℝ), F (q,0)=q ∧
      ∀ t ∈ Icc (-e) e,
        HasDerivWithinAt (fun s => F (q,s)) (parameterField (F (q,t))) (Icc (-e) e) t := by
    simpa only [zero_sub, zero_add] using hF
  have hparam : ∀ q ∈ closedBall q₀ (r : ℝ), ∀ t ∈ Icc (-e) e,
      (F (q,t)).1=q.1 := by
    intro q hq
    let f : ℝ → ℝ := fun s => (F (q,s)).1
    have hC : ContinuousOn f (Icc (-e) e) :=
      continuous_fst.comp_continuousOn ((hcont.comp (continuous_const.prodMk continuous_id).continuousOn)
        (fun _ ht => ⟨hq, by simpa only [zero_sub, zero_add, id_eq] using ht⟩))
    have hd0 : ∀ t ∈ Ioo (-e) e, HasDerivAt f 0 t := by
      intro t ht
      have hd := ((hF' q hq).2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      exact hasFDerivAt_fst.comp_hasDerivAt t hd
    have hm := VdpStrong.mono_from_derivative hC (fun t ht => ⟨0, le_rfl, hd0 t ht⟩)
    have ha := VdpStrong.anti_from_derivative hC (fun t ht => ⟨0, le_rfl, hd0 t ht⟩)
    have h0 : (0:ℝ) ∈ Icc (-e) e := ⟨by linarith, he.le⟩
    have hf0 : f 0=q.1 := congrArg Prod.fst (hF' q hq).1
    intro t ht
    change f t=q.1
    rw [←hf0]
    rcases le_total t 0 with hle | hle
    · exact le_antisymm (hm ht h0 hle) (ha ht h0 hle)
    · exact le_antisymm (ha h0 ht hle) (hm h0 ht hle)
  refine ⟨r,e,by exact_mod_cast hr,he,F,by simpa only [zero_sub,zero_add] using hcont,
    fun q hq => (hF' q hq).1,hparam,?_⟩
  intro q hq t ht
  have ht' := Ioo_subset_Icc_self ht
  have hd := ((hF' q hq).2 t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have drv := hasFDerivAt_snd.comp_hasDerivAt t hd
  change HasDerivAt (fun s => (F (q,s)).2) (vdpField (F (q,t)).1 (F (q,t)).2) t at drv
  rwa [hparam q hq t ht'] at drv

/-- Immediately after a positive turning position the physical velocity is
strictly negative. This only uses the actual derivative at departure. -/
theorem velocity_negative_after_turn {μ a : ℝ} {γ : ℝ → ℝ × ℝ}
    (ha : 0 < a) (h₀ : γ 0=(a,0))
    (hd : HasDerivAt γ (vdpField μ (γ 0)) 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (γ t).2 < 0 := by
  have hf0 : (γ 0).2=0 := by rw [h₀]
  have hv := hasFDerivAt_snd.comp_hasDerivAt 0 hd
  have hvl : HasDerivAt (fun t => (γ t).2) (-a) 0 := by
    simpa [h₀,vdpField,Function.comp_def] using hv
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_neg
    (by rw [hvl.deriv]; exact neg_neg_of_pos ha) hf0
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t ht htpos
  have ht0 : 0<t := htpos
  rw [zero_sub, sign_neg (neg_neg_of_pos ht0)] at ht
  exact sign_eq_neg_one_iff.mp ht

#print axioms joint_local_flow
#print axioms velocity_negative_after_turn

end VdPUnimodality
