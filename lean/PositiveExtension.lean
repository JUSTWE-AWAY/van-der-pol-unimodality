import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.MetricSpace.Lipschitz
import BarrierComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option Elab.async false

namespace VdPUnimodality

open Set Metric
open scoped Topology NNReal

noncomputable section

def positionNumerator (t : ℝ) : ℝ := 2*t*(1-t^2)

private theorem positionNumerator_range {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ positionNumerator t ∧ positionNumerator t ≤ 2 := by
  have hs := (sq_le_sq₀ ht.1 (by norm_num : (0:ℝ) ≤ 1)).2 ht.2
  have hq : 0 ≤ 1-t^2 := by linarith
  unfold positionNumerator
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) ht.1) hq,?_⟩
  calc
    2*t*(1-t^2) ≤ 2*1*(1:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (by norm_num))
        (by linarith [sq_nonneg t]) hq (by norm_num)
    _ = 2 := by norm_num

private def clipped (ρ : ℝ) (f : ℝ → ℝ) (t w : ℝ) : ℝ :=
  positionNumerator t/max w ρ + f t

private theorem clipped_lipschitz {ρ t : ℝ} (f : ℝ → ℝ) (hρ : 0 < ρ) (ht : t ∈ Icc (0:ℝ) 1) :
    LipschitzWith ⟨2/ρ^2,by positivity⟩ (clipped ρ f t) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  have hx := hρ.trans_le (le_max_right x ρ)
  have hy := hρ.trans_le (le_max_right y ρ)
  have hn := positionNumerator_range ht
  have hm := lipschitzWith_iff_dist_le_mul.mp (LipschitzWith.id.max_const ρ) y x
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,id_eq] at hm
  have hdiff :
      clipped ρ f t x-clipped ρ f t y =
        positionNumerator t*((max y ρ-max x ρ)/(max x ρ*max y ρ)) := by
    unfold clipped
    field_simp [hx.ne',hy.ne']
    ring
  rw [Real.dist_eq,Real.dist_eq,hdiff,abs_mul,abs_div,abs_of_nonneg hn.1,
    abs_of_pos (mul_pos hx hy),← mul_div_assoc]
  change positionNumerator t*|max y ρ-max x ρ|/(max x ρ*max y ρ) ≤ 2/ρ^2*|x-y|
  rw [show (2:ℝ)/ρ^2*|x-y| = 2*|x-y|/ρ^2 by ring]
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · rw [abs_sub_comm x y]
    exact mul_le_mul hn.2 hm (abs_nonneg _) (by norm_num)
  · rw [pow_two]
    exact mul_le_mul (le_max_right x ρ) (le_max_right y ρ) hρ.le hx.le

private theorem clipped_antitone {ρ t : ℝ} (f : ℝ → ℝ) (hρ : 0 < ρ) (ht : t ∈ Icc (0:ℝ) 1) :
    Antitone (clipped ρ f t) := by
  intro x y hxy
  unfold clipped
  exact add_le_add (div_le_div_of_nonneg_left (positionNumerator_range ht).1
    (hρ.trans_le (le_max_right x ρ)) (max_le_max_right _ hxy)) le_rfl

private theorem exists_clipped {f : ℝ → ℝ} {l ρ w₀ : ℝ} (hl : 0 ≤ l) (hr : l ≤ 1)
    (hρ : 0 < ρ) (hf : ContinuousOn f (Icc l 1)) :
    ∃ w : ℝ → ℝ, w l=w₀ ∧ ∀ t ∈ Icc l 1,
      HasDerivWithinAt w (clipped ρ f t (w t)) (Icc l 1) t := by
  obtain ⟨x,hx,hmax⟩ := (isCompact_Icc (a:=l) (b:=1)).exists_isMaxOn
    ⟨l,le_rfl,hr⟩ hf.abs
  let L : ℝ≥0 := ⟨2/ρ+|f x|,by positivity⟩
  let K : ℝ≥0 := ⟨2/ρ^2,by positivity⟩
  let t₀ : Icc l (1:ℝ) := ⟨l,le_rfl,hr⟩
  have hregion (t : ℝ) (ht : t ∈ Icc l 1) : t ∈ Icc (0:ℝ) 1 := ⟨hl.trans ht.1,ht.2⟩
  have h : IsPicardLindelof (clipped ρ f) t₀ w₀ L 0 L K := by
    constructor
    · intro t ht
      exact (clipped_lipschitz f hρ (hregion t ht)).lipschitzOnWith
    · intro w _
      unfold clipped positionNumerator
      exact (((continuous_id.const_mul 2).mul (continuous_const.sub (continuous_id.pow 2))).div_const
        (max w ρ)).continuousOn.add hf
    · intro t ht w _
      have hn := positionNumerator_range (hregion t ht)
      have hd := div_nonneg hn.1 (hρ.trans_le (le_max_right w ρ)).le
      have hb := (div_le_div_of_nonneg_right hn.2 (hρ.trans_le (le_max_right w ρ)).le).trans
        (div_le_div_of_nonneg_left (by norm_num) hρ (le_max_right w ρ))
      unfold clipped
      rw [Real.norm_eq_abs]
      apply (abs_add_le _ _).trans
      rw [abs_of_nonneg hd]
      exact add_le_add hb (hmax ht)
    · change (L:ℝ)*max (1-l) (l-l) ≤ (L:ℝ)-0
      rw [sub_zero,sub_self,max_eq_left (sub_nonneg.mpr hr)]
      exact mul_le_of_le_one_right L.coe_nonneg (by linarith)
  obtain ⟨w,hw⟩ := h.exists_forall_mem_closedBall_eq_forall_mem_Icc_hasDerivWithinAt
  exact ⟨w w₀,hw w₀ (mem_closedBall_self (by simp))⟩

/-- A positive lower barrier permits a finite continuation of the normalized
turn speed to the section. The existence theorem first uses a Lipschitz
denominator cut below the barrier, then comparison removes the cut. -/
theorem positive_extension {f b db : ℝ → ℝ} {l ρ w₀ : ℝ}
    (hl : 0 ≤ l) (hr : l ≤ 1) (hρ : 0 < ρ)
    (hf : ContinuousOn f (Icc l 1)) (hb : ContinuousOn b (Icc l 1))
    (hfloor : ∀ t ∈ Icc l 1, ρ ≤ b t)
    (hbar : ∀ t ∈ Ioo l 1,
      HasDerivAt b (db t) t ∧ db t ≤ positionNumerator t/b t+f t)
    (hstart : b l ≤ w₀) :
    ∃ w : ℝ → ℝ, w l=w₀ ∧ ∀ t ∈ Icc l 1, b t ≤ w t ∧
      HasDerivWithinAt w (positionNumerator t/w t+f t) (Icc l 1) t := by
  obtain ⟨w,hw₀,hw⟩ := exists_clipped (w₀:=w₀) hl hr hρ hf
  have hc : ContinuousOn w (Icc l 1) := fun t ht => (hw t ht).continuousWithinAt
  have hle : ∀ t ∈ Icc l 1, b t-w t ≤ 0 := by
    have hinit : b l-w l ≤ 0 := by rw [hw₀]; exact sub_nonpos.mpr hstart
    apply OdaniCompact.nonpositive_of_deriv_nonpos_when_pos (hb.sub hc) _ _ hinit
    · intro t ht
      exact ((hbar t ht).1.sub ((hw t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2))).differentiableAt
    · intro t ht hv
      have ht' := Ioo_subset_Icc_self ht
      have hder := (hbar t ht).1.sub ((hw t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      rw [hder.deriv]
      have hB : db t ≤ clipped ρ f t (b t) := by
        unfold clipped
        rw [max_eq_left (hfloor t ht')]
        exact (hbar t ht).2
      have hwB := clipped_antitone f hρ ⟨hl.trans ht.1.le,ht.2.le⟩ (sub_pos.mp hv).le
      exact sub_nonpos.mpr (hB.trans hwB)
  refine ⟨w,hw₀,?_⟩
  intro t ht
  have h := sub_nonpos.mp (hle t ht)
  refine ⟨h,?_⟩
  have hd := hw t ht
  unfold clipped at hd
  rwa [max_eq_left ((hfloor t ht).trans h)] at hd

#print axioms positive_extension

end

end VdPUnimodality
