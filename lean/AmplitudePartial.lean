import ScalarDrift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity

set_option Elab.async false

namespace VdPUnimodality

open Set

/-- The derivative with respect to the shoot amplitude has a constant-sign
forcing. This comparison proves a strictly positive terminal value, even
when the linear coefficient is singular at zero. -/
theorem terminal_pos_of_forced_drift {q k F : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 1)) (hq0 : q 0 = 0)
    (hk : ContinuousOn k (Icc (1/2) 1))
    (hkn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ k t)
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < F t)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt q (-k t*q t + F t) t) :
    0 < q 1 := by
  have hqn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ q t := by
    intro t ht
    have hab : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
    apply neg_nonpos.mp
    apply Odani.endpoint_nonpos_of_deriv_nonpos_when_pos
      ht.1 (hq.neg.mono hab) (by simp [hq0])
    intro x hx hneg
    have hxi : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le ht.2⟩
    have hqneg : q x < 0 := neg_pos.mp hneg
    have hprod : k x*q x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hkn x hxi) hqneg.le
    refine ⟨-(-k x*q x+F x), ?_, (hd x hxi).neg⟩
    nlinarith [hf x hxi]
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (1/2 : ℝ) ≤ 1)) hk
  let K := k t
  let w : ℝ → ℝ := fun r => Real.exp (K*r) * q r
  have hsub : Icc (1/2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left (by norm_num)
  have hcont : ContinuousOn w (Icc (1/2 : ℝ) 1) := by
    apply ContinuousOn.mul _ (hq.mono hsub)
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hinc : StrictMonoOn w (Icc (1/2 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    rw [interior_Icc]
    intro x hx
    have hi : x ∈ Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0:ℝ) < 1/2).trans hx.1, hx.2⟩
    have he := (((hasDerivAt_id x).const_mul K).exp).mul (hd x hi)
    have he' : HasDerivAt w (Real.exp (K*x) * ((K-k x)*q x + F x)) x := by
      convert he using 1
      · rfl
      · simp only [id_eq, mul_one]
        ring
    rw [he'.deriv]
    have hqx := hqn x ⟨hi.1.le, hi.2.le⟩
    have hmaxx : k x ≤ K := hmax (show x ∈ Icc (1/2 : ℝ) 1 from ⟨hx.1.le, hx.2.le⟩)
    have hs := sub_nonneg.mpr hmaxx
    exact mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos (mul_nonneg hs hqx) (hf x hi))
  have hw0 : 0 ≤ w (1/2) := mul_nonneg (Real.exp_pos _).le
    (hqn _ ⟨by norm_num, by norm_num⟩)
  have h := hw0.trans_lt (hinc ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num))
  exact pos_of_mul_pos_right h (Real.exp_pos _).le

noncomputable def amplitudeDamping (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 + 2*(1-t^2)/(u t)^2)/t

private theorem damping_continuous {u : ℝ → ℝ}
    (hc : ContinuousOn u (Icc 0 1)) (hu : ∀ t ∈ Icc (0 : ℝ) 1, 0 < u t) :
    ContinuousOn (amplitudeDamping u) (Icc (1/2 : ℝ) 1) := by
  have hsub : Icc (1/2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left (by norm_num)
  unfold amplitudeDamping
  exact (continuousOn_const.add ((continuousOn_const.mul
    (continuousOn_const.sub (continuousOn_id.pow 2))).div ((hc.mono hsub).pow 2)
      (fun t ht => pow_ne_zero 2 (hu t (hsub ht)).ne'))).div continuousOn_id
    (fun t ht => ne_of_gt ((by norm_num : (0:ℝ) < 1/2).trans_le ht.1))

private theorem damping_nonneg {u : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ amplitudeDamping u t := by
  have hsq := (sq_le_sq₀ ht.1.le (show (0 : ℝ) ≤ 1 by norm_num)).2 ht.2.le
  have hn : 0 ≤ 1-t^2 := by linarith
  unfold amplitudeDamping
  exact div_nonneg (add_nonneg (by norm_num)
    (div_nonneg (mul_nonneg (by norm_num) hn) (sq_nonneg _))) ht.1.le

/-- Positivity of the difference of the plus and minus amplitude partials at
the section. The hypotheses are the differentiated shooting equations. -/
theorem amplitude_partial_pos {μ a : ℝ} {up um qp qm : ℝ → ℝ}
    (hμ : 0 < μ) (ha : 0 < a)
    (hup : ContinuousOn up (Icc 0 1)) (hum : ContinuousOn um (Icc 0 1))
    (hpu : ∀ t ∈ Icc (0 : ℝ) 1, 0 < up t) (hmu : ∀ t ∈ Icc (0 : ℝ) 1, 0 < um t)
    (hpc : ContinuousOn qp (Icc 0 1)) (hmc : ContinuousOn qm (Icc 0 1))
    (hp0 : qp 0=0) (hm0 : qm 0=0)
    (hpd : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt qp (-amplitudeDamping up t*qp t + 4*μ*a*(1-t^2)^2) t)
    (hmd : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt qm (-amplitudeDamping um t*qm t - 4*μ*a*(1-t^2)^2) t) :
    0 < qp 1-qm 1 := by
  have hF (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < 4*μ*a*(1-t^2)^2 := by
    have hsq := (sq_lt_sq₀ ht.1.le (show (0 : ℝ) ≤ 1 by norm_num)).2 ht.2
    have hs : 0 < 1-t^2 := by linarith
    positivity
  have hp := terminal_pos_of_forced_drift hpc hp0 (damping_continuous hup hpu)
    (fun t ht => damping_nonneg ht) hF hpd
  have hmd' : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun r => -qm r) (-amplitudeDamping um t*(-qm t) + 4*μ*a*(1-t^2)^2) t := by
    intro t ht
    convert (hmd t ht).neg using 1
    ring
  have hm := terminal_pos_of_forced_drift hmc.neg (by simp [hm0]) (damping_continuous hum hmu)
    (fun t ht => damping_nonneg ht) hF hmd'
  change 0 < -qm 1 at hm
  linarith

#print axioms terminal_pos_of_forced_drift
#print axioms amplitude_partial_pos

end VdPUnimodality
