import RegularizedVariations
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Instances.Real.Lemmas

set_option Elab.async false

namespace VdPUnimodality

open Filter Set
open scoped Topology ContDiff

private theorem right_div_limit {f : ℝ → ℝ} {k : ℝ}
    (h : HasDerivAt f k 0) (h0 : f 0 = 0) :
    Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 k) := by
  simpa only [zero_add, h0, sub_zero, smul_eq_mul, mul_comm, div_eq_mul_inv] using
    h.tendsto_slope_zero_right

private theorem right_quadratic_limit {f : ℝ → ℝ}
    (h : ContDiffAt ℝ 2 f 0) (h0 : f 0 = 0) (h1 : deriv f 0 = 0) :
    Tendsto (fun t => f t/t^2) (𝓝[>] (0:ℝ)) (𝓝 (deriv (deriv f) 0/2)) := by
  obtain ⟨v, hv, hfv⟩ := h.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨l, r, hz, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  have hI : Ioo l r ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds hz.1 hz.2
  have huniq : UniqueDiffOn ℝ (Ioo l r) := isOpen_Ioo.uniqueDiffOn
  have ht := taylor_isLittleO (convex_Ioo l r) hz (hfv.mono hs)
  rw [nhdsWithin_eq_nhds.mpr hI] at ht
  have htaylor (x : ℝ) : taylorWithinEval f 2 (Ioo l r) 0 x =
      (deriv (deriv f) 0/2)*x^2 := by
    rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval]
    simp only [Nat.zero_add, Nat.reduceAdd]
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq (h.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)) hz,
      iteratedDerivWithin_eq_iteratedDeriv huniq h hz]
    have h2 : iteratedDeriv 2 f = deriv (deriv f) := by
      change iteratedDeriv (1+1) f = _
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    simp only [h2, iteratedDeriv_one, h0, h1, sub_zero, smul_eq_mul]
    norm_num
    ring
  simp only [htaylor, sub_zero] at ht
  have herr := ht.tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hres := herr.add_const (deriv (deriv f) 0/2)
  rw [zero_add] at hres
  refine hres.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
  have hne : t ≠ 0 := ne_of_gt ht
  field_simp
  ring

/-- Initial first damping variation from the ODE and regularity at the
turn. The equation is used on the right of zero. -/
theorem first_variation_turn {u p F : ℝ → ℝ}
    (hu : ContinuousAt u 0) (hu0 : u 0 = Real.sqrt 2)
    (hp : ContDiffAt ℝ 1 p 0) (hp0 : p 0 = 0) (hF : ContinuousAt F 0)
    (heq : ∀ᶠ t in 𝓝[>] (0:ℝ),
      deriv p t + (1+2*(1-t^2)/(u t)^2)*(p t/t) = F t) :
    Tendsto (fun t => p t/t) (𝓝[>] (0:ℝ)) (𝓝 (F 0/3)) := by
  have hu2 : u 0 ^ 2 = 2 := by rw [hu0, Real.sq_sqrt (by norm_num)]
  let c := fun t : ℝ => 1+2*(1-t^2)/(u t)^2
  have hu0' : u 0 ^ 2 ≠ 0 := by rw [hu2]; norm_num
  have hc : ContinuousAt c 0 := by
    unfold c
    exact continuousAt_const.add (((continuousAt_const.sub (continuousAt_id.pow 2)).const_mul 2).div
      (hu.pow 2) hu0')
  have hc0 : c 0 = 2 := by simp [c, hu2]; norm_num
  have hc' := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  rw [hc0] at hc'
  have hp' := (hp.derivWithin (m := 0) (by norm_num)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hq := right_div_limit (hp.differentiableAt one_ne_zero).hasDerivAt hp0
  have hsum := hp'.add (hc'.mul hq)
  have hval := tendsto_nhds_unique (hsum.congr' heq)
    (hF.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  have he : deriv p 0 = F 0/3 := by linarith
  rwa [he] at hq

/-- Initial second damping variation. Dividing the differential equation
first by t and then by t² gives the vanishing linear coefficient and the
quadratic limit. -/
theorem second_variation_turn {z p B C : ℝ → ℝ} {r : ℝ}
    (hz : ContDiffAt ℝ 2 z 0) (hz0 : z 0 = 0)
    (hB : ContinuousAt B 0) (hB0 : B 0 = 2) (hC : ContinuousAt C 0)
    (hp : Tendsto (fun t => p t/t) (𝓝[>] (0:ℝ)) (𝓝 r))
    (heq : ∀ᶠ t in 𝓝[>] (0:ℝ), t * deriv z t + B t*z t = C t * (p t)^2) :
    Tendsto (fun t => z t/t^2) (𝓝[>] (0:ℝ)) (𝓝 (C 0*r^2/4)) := by
  have hle : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hB' := hB.tendsto.mono_left hle
  rw [hB0] at hB'
  have hC' := hC.tendsto.mono_left hle
  have hd := hz.derivWithin (m := 1) (by norm_num)
  have hd' := hd.continuousAt.tendsto.mono_left hle
  have ht := (continuousAt_id : ContinuousAt (fun t : ℝ => t) 0).tendsto.mono_left hle
  have hz' := right_div_limit (hz.differentiableAt (by norm_num)).hasDerivAt hz0
  have hf := hC'.mul (hp.pow 2)
  have hsum₁ := hd'.add (hB'.mul hz')
  have he₁ : (fun t => deriv z t + B t*(z t/t)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun t => t*(C t*(p t/t)^2)) := by
    filter_upwards [heq, self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t h ht
    have hne : t ≠ 0 := ne_of_gt ht
    field_simp
    linear_combination h
  have hv₁ := tendsto_nhds_unique (hsum₁.congr' he₁) (ht.mul hf)
  have hz1 : deriv z 0 = 0 := by
    simp only [id_eq, zero_mul] at hv₁
    linarith
  have hz₂ := right_quadratic_limit hz hz0 hz1
  have hd₂ := right_div_limit (hd.differentiableAt one_ne_zero).hasDerivAt hz1
  have hsum₂ := hd₂.add (hB'.mul hz₂)
  have he₂ : (fun t => deriv z t/t + B t*(z t/t^2)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun t => C t*(p t/t)^2) := by
    filter_upwards [heq, self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t h ht
    have hne : t ≠ 0 := ne_of_gt ht
    field_simp
    linear_combination h
  have hv₂ := tendsto_nhds_unique (hsum₂.congr' he₂) hf
  have hval : deriv (deriv z) 0/2 = C 0*r^2/4 := by linarith
  rwa [hval] at hz₂

#print axioms first_variation_turn
#print axioms second_variation_turn

end VdPUnimodality
