import StrictUnimodality
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace VdPUnimodality

open Filter Set
open scoped Topology

/-- Total derivative with the parameter in the first coordinate and the
turning amplitude in the second coordinate. -/
noncomputable def partials (parameter amplitude : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  parameter • ContinuousLinearMap.fst ℝ ℝ ℝ +
    amplitude • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem partials_apply (g h : ℝ) (v : ℝ × ℝ) :
    partials g h v = g * v.1 + h * v.2 := by
  simp [partials]

private theorem partials_inr_invertible {g h : ℝ} (hh : h ≠ 0) :
    (partials g h ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := h⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · ext
    simp [hh]
  · ext
    simp [hh]

/-- Implicit differentiation at the globally identified root of a two-variable
mismatch. The local branch produced by the IFT agrees with the designated root
by uniqueness, with no prior continuity assumption on that designation. -/
theorem shootingRoot_hasDerivAt {G : ℝ × ℝ → ℝ} {A : ℝ → ℝ} {lower : ℝ}
    {x g h : ℝ} (hx : 0 < x)
    (hA : lower < A x) (hz : G (x, A x) = 0)
    (hunique : ∀ μ > 0, ∀ a > lower, G (μ, a) = 0 → a = A μ)
    (hG : HasStrictFDerivAt G (partials g h) (x, A x)) (hh : h ≠ 0) :
    HasDerivAt A (-g / h) x := by
  have hinv := partials_inr_invertible (g := g) hh
  let ψ := hG.implicitFunctionOfProdDomain hinv
  have hψt : Tendsto ψ (𝓝 x) (𝓝 (A x)) := hG.tendsto_implicitFunctionOfProdDomain hinv
  have hzero : ∀ᶠ μ in 𝓝 x, G (μ, ψ μ) = G (x, A x) :=
    hG.eventually_apply_implicitFunctionOfProdDomain hinv
  have hψA : A =ᶠ[𝓝 x] ψ := by
    filter_upwards [eventually_gt_nhds hx, hψt.eventually (eventually_gt_nhds hA), hzero]
      with μ hμ ha heq
    exact (hunique μ hμ (ψ μ) ha (heq.trans hz)).symm
  have hdψ := (hG.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.hasDerivAt
  have hdA : HasDerivAt A (deriv A x) x :=
    (hdψ.congr_of_eventuallyEq hψA).differentiableAt.hasDerivAt
  have hPath := (hasDerivAt_id x).prodMk hdA
  have hdComp := hG.hasFDerivAt.comp_hasDerivAt x hPath
  have hConst : (fun μ => (0 : ℝ)) =ᶠ[𝓝 x] (G ∘ fun μ => (μ, A μ)) := by
    filter_upwards [hzero, hψA] with μ hm ha
    change 0 = G (μ, A μ)
    rw [ha, hm, hz]
  have hD := (hdComp.congr_of_eventuallyEq hConst).deriv
  rw [deriv_const, partials_apply, mul_one] at hD
  change 0 = g + h * deriv A x at hD
  have hvalue : deriv A x = -g / h := by
    apply (eq_div_iff hh).2
    linarith only [hD, mul_comm h (deriv A x)]
  exact hvalue ▸ hdA

/-- At a zero of the evaluated parameter sensitivity, the amplitude derivative
vanishes. Thus the derivative along the root is exactly the second parameter
partial of the mismatch, even when the mixed partial is nonzero. -/
theorem rootSensitivity_deriv_at_zero {A : ℝ → ℝ} {P : ℝ × ℝ → ℝ}
    {x p q d : ℝ} (hz : P (x, A x) = 0)
    (hA : HasDerivAt A (-P (x, A x) / d) x)
    (hP : HasFDerivAt P (partials p q) (x, A x)) :
    HasDerivAt (fun μ => P (μ, A μ)) p x := by
  rw [hz, neg_zero, zero_div] at hA
  simpa only [Function.comp_def, id_eq, partials_apply, mul_one, mul_zero, add_zero]
    using hP.comp_hasDerivAt x ((hasDerivAt_id x).prodMk hA)

/-- From certified root brackets and a positive amplitude partial, there is a
unique admissible root, with precisely the analytic data needed for the IFT. -/
theorem shootingRoot_unique {G : ℝ × ℝ → ℝ} {D : ℝ × ℝ → ℝ} {lower x l r : ℝ}
    (hl : lower < l) (hlr : l < r)
    (hg : ∀ a > lower, HasDerivAt (fun b => G (x, b)) (D (x, a)) a)
    (hd : ∀ a > lower, 0 < D (x, a))
    (hleft : G (x, l) < 0) (hright : 0 < G (x, r)) :
    ∃ a ∈ Ioo l r, G (x, a) = 0 ∧ ∀ b > lower, G (x, b) = 0 → b = a := by
  have hc : ContinuousOn (fun b => G (x, b)) (Ioi lower) :=
    fun b hb => (hg b hb).continuousAt.continuousWithinAt
  have hm : StrictMonoOn (fun b => G (x, b)) (Ioi lower) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi lower) hc
    rw [interior_Ioi]
    intro b hb
    rw [(hg b hb).deriv]
    exact hd b hb
  have hs : Icc l r ⊆ Ioi lower := fun a ha => hl.trans_le ha.1
  obtain ⟨a, ha, ha0⟩ := intermediate_value_Icc hlr.le (hc.mono hs)
    (show (0 : ℝ) ∈ Icc (G (x, l)) (G (x, r)) from ⟨hleft.le, hright.le⟩)
  have ha' : a ∈ Ioo l r :=
    ⟨lt_of_le_of_ne ha.1 (fun h => hleft.ne (h ▸ ha0)),
     lt_of_le_of_ne ha.2 (fun h => hright.ne' (h ▸ ha0))⟩
  exact ⟨a, ha', ha0, fun b hb hb0 => hm.injOn hb (hs ha) (hb0.trans ha0.symm)⟩

/-- End of the analytic reduction. All shooting and sensitivity estimates are
explicit hypotheses on the positive root. In particular the transition condition
is used at every stationary point, making the conclusion strictly unimodal. -/
theorem shootingAmplitude_strictUnimodality
    {A : ℝ → ℝ} {G P D J C : ℝ × ℝ → ℝ} {lower l r : ℝ}
    (hl : 0 < l) (hlr : l < r)
    (hA : ∀ μ > 0, lower < A μ)
    (hz : ∀ μ > 0, G (μ, A μ) = 0)
    (hunique : ∀ μ > 0, ∀ a > lower, G (μ, a) = 0 → a = A μ)
    (hG : ∀ μ > 0, HasStrictFDerivAt G (partials (P (μ, A μ)) (D (μ, A μ))) (μ, A μ))
    (hD : ∀ μ > 0, 0 < D (μ, A μ))
    (hP : ∀ μ > 0, HasFDerivAt P (partials (J (μ, A μ)) (C (μ, A μ))) (μ, A μ))
    (hinc : ∀ μ ∈ Ioc 0 l, P (μ, A μ) < 0)
    (hdec : ∀ μ ∈ Ici r, 0 < P (μ, A μ))
    (htrans : ∀ μ ∈ Icc l r, P (μ, A μ) = 0 → 0 < J (μ, A μ)) :
    ∃ peak ∈ Ioo l r, deriv A peak = 0 ∧
      StrictMonoOn A (Ioc 0 peak) ∧ StrictAntiOn A (Ici peak) ∧
      IsPositivePeak A peak ∧ ∀ x, IsPositivePeak A x → x = peak := by
  have hDA (x : ℝ) (hx : 0 < x) : HasDerivAt A (-P (x, A x) / D (x, A x)) x :=
    shootingRoot_hasDerivAt hx (hA x hx) (hz x hx) hunique (hG x hx) (hD x hx).ne'
  have hcont : ContinuousOn (fun x => P (x, A x)) (Icc l r) := by
    intro x hx
    have hx0 := hl.trans_le hx.1
    have hpath : ContinuousAt (fun y => (y, A y)) x :=
      continuousAt_id.prodMk (hDA x hx0).continuousAt
    have hcomp : ContinuousAt (P ∘ fun y => (y, A y)) x :=
      (hP x hx0).continuousAt.comp_of_eq hpath rfl
    exact hcomp.continuousWithinAt
  apply strictUnimodality_of_sensitivity hl hlr hcont hinc hdec ?_ hDA hD
  intro x hx hxzero
  have hx0 := hl.trans_le hx.1
  rw [(rootSensitivity_deriv_at_zero hxzero (hDA x hx0) (hP x hx0)).deriv]
  exact htrans x hx hxzero

#print axioms shootingRoot_hasDerivAt
#print axioms rootSensitivity_deriv_at_zero
#print axioms shootingRoot_unique
#print axioms shootingAmplitude_strictUnimodality

end VdPUnimodality
