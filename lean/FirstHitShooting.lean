import FiniteFlow
import NormalizedExistence

set_option Elab.async false

namespace VdPUnimodality

open Filter Set
open scoped Topology ContDiff

noncomputable section

structure DescendingHit (m a x : ℝ) where
  time : ℝ
  trajectory : ℝ→PhaseState
  time_pos : 0<time
  curve : IsIntegralCurveOn trajectory (fun _ => parameterField) (Icc 0 time)
  start : trajectory 0 = (m,a,0)
  position : (trajectory time).2.1=x
  strictBefore : ∀ s ∈ Ico (0:ℝ) time, x < (trajectory s).2.1
  velocity : (trajectory time).2.2<0

theorem DescendingHit.terminal_unique {m a x : ℝ} (H J : DescendingHit m a x) :
    H.time=J.time ∧ H.trajectory H.time=J.trajectory J.time := by
  have htime (P Q : DescendingHit m a x) : P.time ≤ Q.time := by
    by_contra! h
    have hcur := P.curve.mono (Icc_subset_Icc_right h.le)
    have heq := finite_arc_unique Q.time_pos.le hcur Q.curve (P.start.trans Q.start.symm)
      (show Q.time ∈ Icc 0 Q.time from ⟨Q.time_pos.le,le_rfl⟩)
    have hs := P.strictBefore Q.time ⟨Q.time_pos.le,h⟩
    rw [heq,Q.position] at hs
    exact (lt_irrefl _) hs
  have h := le_antisymm (htime H J) (htime J H)
  refine ⟨h,?_⟩
  have heq := finite_arc_unique H.time_pos.le H.curve
    (J.curve.mono (Icc_subset_Icc_right h.le)) (H.start.trans J.start.symm)
    (show H.time ∈ Icc 0 H.time from ⟨H.time_pos.le,le_rfl⟩)
  exact heq.trans (congrArg J.trajectory h)

def firstHitSpeed (p : TurnInput) : ℝ := by
  classical
  exact if h : Nonempty (DescendingHit p.1.1 p.1.2 (p.1.2*(1-p.2^2))) then
    let H := Classical.choice h;
    -(H.trajectory H.time).2.2 / (p.1.2*p.2)
  else 0

theorem firstHitSpeed_eq {m a t : ℝ} (H : DescendingHit m a (a*(1-t^2))) :
    firstHitSpeed ((m,a),t) = -(H.trajectory H.time).2.2/(a*t) := by
  unfold firstHitSpeed
  rw [dite_eq_left (show Nonempty (DescendingHit m a (a*(1-t^2))) from ⟨H⟩)]
  let J : DescendingHit m a (a*(1-t^2)) := Classical.choice ⟨H⟩
  have h := (J.terminal_unique H).2
  change -(J.trajectory J.time).2.2/(a*t) = _
  rw [h]

theorem NormalizedShoot.exists_first_hit {m a t : ℝ} (S : NormalizedShoot m a)
    (ha : 0<a) (ht : t ∈ Ioc (0:ℝ) 1) :
    ∃ H : DescendingHit m a (a*(1-t^2)), (H.trajectory H.time).2.2=-a*t*S.u t := by
  obtain ⟨clock,h0,hC⟩ := S.exists_physicalClock
  let γ := fun s => (m,S.shape (clock.symm s))
  have hT : 0<clock t := by simpa only [h0] using clock.strictMono ht.1
  have hinv0 : clock.symm 0=0 := by simpa only [h0] using clock.symm_apply_apply 0
  have hEnd : (γ (clock t)).2=S.shape t := by simp [γ]
  have hν : (γ (clock t)).2.2=-a*t*S.u t := congrArg Prod.snd hEnd
  refine ⟨⟨clock t,γ,hT,?_,?_,congrArg Prod.fst hEnd,?_,?_⟩,hν⟩
  · intro s hs
    have h := hC s ⟨hs.1,hs.2.trans (clock.monotone ht.2)⟩
    exact (hasDerivWithinAt_const s (Icc 0 (clock t)) m).prodMk
      (h.mono (Icc_subset_Icc_right (clock.monotone ht.2)))
  · simp [γ,hinv0,NormalizedShoot.shape]
  · intro s hs
    have hle : 0≤clock.symm s := by simpa only [hinv0] using clock.symm.monotone hs.1
    have hlt : clock.symm s<t := by simpa using clock.symm.strictMono hs.2
    have hsq := (sq_lt_sq₀ hle ht.1.le).2 hlt
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left hsq 1) ha
  · rw [hν]
    rw [show -a*t*S.u t = -(a*t*S.u t) by ring]
    exact neg_lt_zero.mpr (mul_pos (mul_pos ha ht.1) (S.positive t ⟨ht.1.le,ht.2⟩))

/-- The speed selected by the actual first hit equals the unique positive
normalized shoot at every normalized position strictly after the turn. -/
theorem NormalizedShoot.first_hit_speed {m a t : ℝ} (S : NormalizedShoot m a)
    (ha : 0<a) (ht : t ∈ Ioc (0:ℝ) 1) :
    firstHitSpeed ((m,a),t) = S.u t := by
  obtain ⟨H,h⟩ := S.exists_first_hit ha ht
  rw [firstHitSpeed_eq H,h]
  field_simp [ha.ne',ht.1.ne']

#print axioms DescendingHit.terminal_unique
#print axioms NormalizedShoot.first_hit_speed

end

end VdPUnimodality
