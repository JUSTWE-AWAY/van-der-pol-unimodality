import ShootingFamily
import Mathlib.Tactic.Positivity

set_option Elab.async false

namespace VdPUnimodality.SmoothNormalizedFamily

open Set Filter OdaniUnimodal.Replay
open scoped Topology ContDiff

private theorem amplitude_variation (N : SmoothNormalizedFamily) {μ a σ t : ℝ}
    (ha : Real.sqrt 3 < a) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => dparameter (N.amplitudeSlice μ σ) (s,a))
      (-amplitudeDamping (fun s => N.amplitudeSlice μ σ (s,a)) t *
          dparameter (N.amplitudeSlice μ σ) (t,a) + σ*(4*μ*a*(1-t^2)^2)) t := by
  let U := N.amplitudeSlice μ σ
  let F : Coordinates → ℝ := fun p => μ*firstForcing (p.2^2) σ p.1
  have hs := N.amplitudeSlice_smooth (μ:=μ) (σ:=σ) ha (Ioo_subset_Icc_self ht)
  have hforc : HasDerivAt (fun b => F (t,b)) (σ*(4*μ*a*(1-t^2)^2)) a := by
    have h := ((((hasDerivAt_pow 2 a).mul_const ((1-t^2)^2)).sub_const 1)).const_mul (μ*(σ*2))
    convert h using 1
    · funext b
      unfold F firstForcing
      ring
    · norm_num
      ring
  have heq : dtime U =ᶠ[𝓝 (t,a)] (fun p => shootDrift p.1 (U p)+F p) :=
    eventually_of_mem ((isOpen_Ioo.prod isOpen_Ioi).mem_nhds ⟨ht,ha⟩)
      (fun p hp => N.amplitudeSlice_equation hp.2 hp.1)
  have hu : U (t,a) ≠ 0 := (N.positive (-σ*μ) a ha t (Ioo_subset_Icc_self ht)).ne'
  have hd := variationOfAdditiveForcing (hs.of_le (by simp)) ht.1.ne' hu heq hforc
  have hD := (dparameter_contDiffAt (n:=1) (hs.of_le (by simp))).differentiableAt one_ne_zero
  have h := time_hasDerivAt hD
  rw [hd] at h
  convert h using 1
  simp only [drift_u,amplitudeDamping,neg_div]

private theorem amplitude_variation_zero (N : SmoothNormalizedFamily) {μ a σ : ℝ}
    (ha : Real.sqrt 3 < a) : dparameter (N.amplitudeSlice μ σ) (0,a) = 0 := by
  have h := parameter_hasDerivAt
    ((N.amplitudeSlice_smooth (μ:=μ) (σ:=σ) ha (t:=0) (by norm_num)).differentiableAt (by simp))
  have hE : (fun b : ℝ => N.amplitudeSlice μ σ (0,b)) =ᶠ[𝓝 a] fun _ => Real.sqrt 2 := by
    filter_upwards [eventually_gt_nhds ha] with b hb
    exact N.turn (-σ*μ) b hb
  exact h.unique ((hasDerivAt_const a (Real.sqrt 2)).congr_of_eventuallyEq hE)

private theorem amplitude_variation_cont (N : SmoothNormalizedFamily) {μ a σ : ℝ}
    (ha : Real.sqrt 3 < a) :
    ContinuousOn (fun s => dparameter (N.amplitudeSlice μ σ) (s,a)) (Icc 0 1) := by
  intro t ht
  have hs := N.amplitudeSlice_smooth (μ:=μ) (σ:=σ) ha ht
  have hd := dparameter_contDiffAt (n:=1) (hs.of_le (by simp))
  have hl : ContinuousAt (fun t : ℝ => (t,a)) t := continuousAt_id.prodMk continuousAt_const
  have hc := ContinuousAt.comp (f:=fun s : ℝ => (s,a)) hd.continuousAt hl
  exact hc.continuousWithinAt

theorem amplitude_partial_positive (N : SmoothNormalizedFamily) {μ a : ℝ}
    (hμ : 0 < μ) (ha : Real.sqrt 3 < a) : 0 < ampPartial N.G (μ,a) := by
  let w (σ : ℝ) := N.amplitudeSlice μ σ
  have hu (σ : ℝ) : ContinuousOn (fun t => w σ (t,a)) (Icc 0 1) := by
    intro t ht
    have hl : ContinuousAt (fun t : ℝ => (t,a)) t := continuousAt_id.prodMk continuousAt_const
    have hc := ContinuousAt.comp (f:=fun s : ℝ => (s,a))
      (N.amplitudeSlice_smooth (μ:=μ) (σ:=σ) ha ht).continuousAt hl
    exact hc.continuousWithinAt
  have hp (σ : ℝ) : ∀ t ∈ Icc (0:ℝ) 1, 0 < w σ (t,a) :=
    N.positive (-σ*μ) a ha
  have hpos := VdPUnimodality.amplitude_partial_pos (μ:=μ) (a:=a) hμ
    ((Real.sqrt_nonneg 3).trans_lt ha) (hu 1) (hu (-1)) (hp 1) (hp (-1))
    (amplitude_variation_cont N ha) (amplitude_variation_cont N ha)
    (amplitude_variation_zero N ha) (amplitude_variation_zero N ha)
    (fun t ht => by simpa only [one_mul] using amplitude_variation N (σ:=1) ha ht)
    (fun t ht => by
      simpa only [neg_one_mul,← sub_eq_add_neg] using amplitude_variation N (σ:= -1) ha ht)
  have hG := parameter_hasDerivAt ((N.smooth_G (m:=μ) ha).differentiableAt (by simp))
  have hp := parameter_hasDerivAt ((N.amplitudeSlice_smooth (μ:=μ) (σ:=1) ha
    (t:=1) (by norm_num)).differentiableAt (by simp))
  have hm := parameter_hasDerivAt ((N.amplitudeSlice_smooth (μ:=μ) (σ:= -1) ha
    (t:=1) (by norm_num)).differentiableAt (by simp))
  have hc : (fun b => N.G (μ,b)) = fun b => N.amplitudeSlice μ 1 (1,b)-N.amplitudeSlice μ (-1) (1,b) := by
    funext b
    simp [G,amplitudeSlice]
  rw [hc] at hG
  have he := hG.unique (hp.fun_sub hm)
  change 0 < dparameter N.G (μ,a)
  rw [he]
  exact hpos

theorem mismatch_strict (N : SmoothNormalizedFamily) {μ : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (fun a => N.G (μ,a)) (Ioi (Real.sqrt 3)) := by
  have hdiff (a : ℝ) (ha : a ∈ Ioi (Real.sqrt 3)) :
      HasDerivAt (fun b => N.G (μ,b)) (ampPartial N.G (μ,a)) a :=
    parameter_hasDerivAt ((N.smooth_G (m:=μ) ha).differentiableAt (by simp))
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun a ha =>
    (hdiff a ha).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro a ha
  rw [(hdiff a ha).deriv]
  exact N.amplitude_partial_positive hμ ha

theorem beta_mismatch_strict (N : SmoothNormalizedFamily) {μ : ℝ} (hμ : 0 < μ)
    {a b : ℝ} (ha : 3 < a) (hb : 3 < b) (hab : a < b) :
    N.certifiedFamily.mismatch a ha μ < N.certifiedFamily.mismatch b hb μ := by
  rw [N.mismatch_eq ha,N.mismatch_eq hb]
  have h3 : (0:ℝ) ≤ 3 := by norm_num
  exact N.mismatch_strict hμ (Real.sqrt_lt_sqrt h3 ha) (Real.sqrt_lt_sqrt h3 hb)
    (Real.sqrt_lt_sqrt (h3.trans ha.le) hab)

theorem peak_curvature (N : SmoothNormalizedFamily) {μ a : ℝ}
    (hμ : μ ∈ Icc (16/5 : ℝ) (17/5)) (ha : Real.sqrt 3 < a) (hm : N.G (μ,a)=0) :
    0 < paramPartial (paramPartial N.G) (μ,a) := by
  have hμ0 : 0 < μ := (by norm_num : (0:ℝ) < 16/5).trans_le hμ.1
  have ha0 := (Real.sqrt_nonneg 3).trans_lt ha
  have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg 3) ha0.le).2 ha
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hsq
  have hs : Real.sqrt (a^2) = a := by rw [Real.sqrt_sq ha0.le]
  have hG : N.certifiedFamily.mismatch (a^2) hsq μ = 0 := by
    rw [N.mismatch_eq hsq,hs,hm]
  have h := peak_curvature_at_match N.certifiedFamily hμ (N.beta_mismatch_strict hμ0) hsq hG
  rwa [N.second_eq_partial hsq,hs] at h

#print axioms amplitude_partial_positive
#print axioms peak_curvature

end VdPUnimodality.SmoothNormalizedFamily
