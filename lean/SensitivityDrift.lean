import SensitivityArithmetic
import ScalarDrift
import Mathlib.Tactic.FieldSimp

/-! Exact weighted-error differential identities for parameter sensitivities,
and a finite closed-cover contraction theorem. Reuses the frozen upper-bound
ScalarDrift analytic comparison theorem read-only. -/

noncomputable section

namespace UnimodalityWeak

open Set

def linShoot (t u : ℝ) : ℝ := -(1 + 2 * (1 - t ^ 2) / u ^ 2) / t
def weightedDamping (t u : ℝ) : ℝ := 2 * (1 - t ^ 2) / (t * u ^ 2)

theorem weightedDamping_nonneg {t u : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ weightedDamping t u := by
  have hsq := (sq_le_sq₀ ht.le (show (0 : ℝ) ≤ 1 by norm_num)).2 ht1
  have hS : 0 ≤ 1 - t ^ 2 := by nlinarith
  unfold weightedDamping
  exact div_nonneg (mul_nonneg (by norm_num) hS) (mul_nonneg ht.le (sq_nonneg _))

theorem p_weighted_drift {t A D : ℝ} {u U p P : ℝ → ℝ}
    (ht : 0 < t) (hu : 0 < u t) (hU : 0 < U t)
    (hp : HasDerivAt p (linShoot t (u t) * p t + A) t)
    (hP : HasDerivAt P (linShoot t (U t) * P t + A + D / (t * (U t) ^ 2)) t) :
    HasDerivAt (fun s => s * (p s - P s))
      (-weightedDamping t (u t) * (t * (p t - P t)) +
        2 * (1 - t ^ 2) * (1 / (U t) ^ 2 - 1 / (u t) ^ 2) * P t - D / (U t) ^ 2) t := by
  convert (hasDerivAt_id t).mul (hp.sub hP) using 1
  · rfl
  · simp only [Pi.sub_apply, id_eq, one_mul]
    unfold weightedDamping linShoot
    field_simp [ht.ne', hu.ne', hU.ne']
    ring

theorem z_weighted_drift {t D : ℝ} {u U p P z Z : ℝ → ℝ}
    (ht : 0 < t) (hu : 0 < u t) (hU : 0 < U t)
    (hz : HasDerivAt z (linShoot t (u t) * z t + 4 * (1 - t ^ 2) * (p t) ^ 2 / (t * (u t) ^ 3)) t)
    (hZ : HasDerivAt Z (linShoot t (U t) * Z t + 4 * (1 - t ^ 2) * (P t) ^ 2 / (t * (U t) ^ 3) +
      D / (t * (U t) ^ 3)) t) :
    HasDerivAt (fun s => s * (z s - Z s))
      (-weightedDamping t (u t) * (t * (z t - Z t)) +
        2 * (1 - t ^ 2) * (1 / (U t) ^ 2 - 1 / (u t) ^ 2) * Z t +
        4 * (1 - t ^ 2) * ((p t) ^ 2 / (u t) ^ 3 - (P t) ^ 2 / (U t) ^ 3) - D / (U t) ^ 3) t := by
  convert (hasDerivAt_id t).mul (hz.sub hZ) using 1
  · rfl
  · simp only [Pi.sub_apply, id_eq, one_mul]
    unfold weightedDamping linShoot
    field_simp [ht.ne', hu.ne', hU.ne']
    ring

theorem w_weighted_drift {t D : ℝ} {u U p P z Z w W : ℝ → ℝ}
    (ht : 0 < t) (hu : 0 < u t) (hU : 0 < U t)
    (hw : HasDerivAt w (linShoot t (u t) * w t + 12 * (1 - t ^ 2) * p t * z t / (t * (u t) ^ 3) -
      12 * (1 - t ^ 2) * (p t) ^ 3 / (t * (u t) ^ 4)) t)
    (hW : HasDerivAt W (linShoot t (U t) * W t + 12 * (1 - t ^ 2) * P t * Z t / (t * (U t) ^ 3) -
      12 * (1 - t ^ 2) * (P t) ^ 3 / (t * (U t) ^ 4) + D / (t * (U t) ^ 4)) t) :
    HasDerivAt (fun s => s * (w s - W s))
      (-weightedDamping t (u t) * (t * (w t - W t)) +
        2 * (1 - t ^ 2) * (1 / (U t) ^ 2 - 1 / (u t) ^ 2) * W t +
        12 * (1 - t ^ 2) * (p t * z t / (u t) ^ 3 - P t * Z t / (U t) ^ 3) -
        12 * (1 - t ^ 2) * ((p t) ^ 3 / (u t) ^ 4 - (P t) ^ 3 / (U t) ^ 4) - D / (U t) ^ 4) t := by
  convert (hasDerivAt_id t).mul (hw.sub hW) using 1
  · rfl
  · simp only [Pi.sub_apply, id_eq, one_mul]
    unfold weightedDamping linShoot
    field_simp [ht.ne', hu.ne', hU.ne']
    ring

/-- Uniform weighted error on a finite adjacent-cell cover, where derivative
equations are required only inside cells and seams are continuous. -/
theorem weighted_drift_on_cover {n : ℕ} {nodes : ℕ → ℝ} {w damping force : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hzero : nodes 0 = 0) (hwzero : w 0 = 0)
    (hnode : ∀ j ≤ n, nodes j ∈ Icc (0 : ℝ) 1)
    (hmono : ∀ j < n, nodes j ≤ nodes (j + 1))
    (hcover : ∀ x ∈ Icc (0 : ℝ) 1, ∃ j < n, x ∈ Icc (nodes j) (nodes (j + 1)))
    (hcont : ContinuousOn w (Icc 0 1))
    (hwd : ∀ j < n, ∀ t ∈ Ioo (nodes j) (nodes (j + 1)),
      HasDerivAt w (-damping t * w t + force t) t)
    (hd : ∀ j < n, ∀ t ∈ Ioo (nodes j) (nodes (j + 1)), 0 ≤ damping t)
    (hf : ∀ j < n, ∀ t ∈ Ioo (nodes j) (nodes (j + 1)), |force t| ≤ K) :
    ∀ x ∈ Icc (0 : ℝ) 1, |w x| ≤ K * x := by
  have hlocal : ∀ j < n, ∀ x ∈ Icc (nodes j) (nodes (j + 1)),
      |w x| ≤ |w (nodes j)| + K * (x - nodes j) := by
    intro j hj x hx
    have hsub : Icc (nodes j) x ⊆ Icc (0 : ℝ) 1 := by
      intro t ht
      exact ⟨(hnode j hj.le).1.trans ht.1, ht.2.trans (hx.2.trans (hnode (j+1) (by omega)).2)⟩
    have hi : ∀ t ∈ Ioo (nodes j) x, t ∈ Ioo (nodes j) (nodes (j + 1)) := fun t ht =>
      ⟨ht.1, ht.2.trans_le hx.2⟩
    exact Odani.drift_abs_le_of_uniform_forcing hx.1 hK (hcont.mono hsub)
      (fun t ht => hwd j hj t (hi t ht)) (fun t ht => hd j hj t (hi t ht))
      (fun t ht => hf j hj t (hi t ht))
  have hend : ∀ j ≤ n, |w (nodes j)| ≤ K * nodes j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [hzero, hwzero]
    | succ j ih =>
      intro hj
      have hj' : j < n := by omega
      have hprev := ih (by omega)
      calc
        |w (nodes (j + 1))| ≤ |w (nodes j)| + K * (nodes (j + 1) - nodes j) :=
          hlocal j hj' (nodes (j + 1)) ⟨hmono j hj', le_rfl⟩
        _ ≤ K * nodes j + K * (nodes (j + 1) - nodes j) := add_le_add hprev le_rfl
        _ = K * nodes (j + 1) := by ring
  intro x hx
  obtain ⟨j,hj,hcell⟩ := hcover x hx
  calc
    |w x| ≤ |w (nodes j)| + K * (x - nodes j) := hlocal j hj x hcell
    _ ≤ K * nodes j + K * (x - nodes j) := add_le_add (hend j hj.le) le_rfl
    _ = K * x := by ring

theorem unweight_error {t e K : ℝ} (ht : 0 < t) (h : |t * e| ≤ K * t) : |e| ≤ K := by
  rw [abs_mul, abs_of_pos ht] at h
  have h' : t * |e| ≤ t * K := by simpa [mul_comm] using h
  exact le_of_mul_le_mul_left h' ht

#print axioms p_weighted_drift
#print axioms z_weighted_drift
#print axioms w_weighted_drift
#print axioms weighted_drift_on_cover

end UnimodalityWeak
