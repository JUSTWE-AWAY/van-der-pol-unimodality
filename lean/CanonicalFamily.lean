import AnalyticFirstHit
import ShootingFamily

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace VdPUnimodality

open Filter Set Metric
open scoped Topology ContDiff

noncomputable section

private def reflected (p : TurnInput) : TurnInput := ((-p.1.1,p.1.2),-p.2)

def canonicalSpeed (p : TurnInput) : ℝ :=
  if 0<p.2 then firstHitSpeed p
  else if p.2<0 then firstHitSpeed (reflected p)
  else Real.sqrt 2

private theorem turn_first_hit {m a : ℝ} (C : AnalyticTurn m a)
    {p : TurnInput} {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (ht : 0<σ*C.time p)
    (hcoord : C.phase (p.1,C.time p)=(p.1.2*(1-p.2^2),-p.1.2*p.2*C.speed p))
    (hNear : ∀ s, |s|≤|C.time p| →
      HasDerivAt (fun u => C.phase (p.1,u)) (vdpField p.1.1 (C.phase (p.1,s))) s ∧
      (s=0 → C.phase (p.1,s)=(p.1.2,0)) ∧
      (0<s → (C.phase (p.1,s)).2<0) ∧ (s<0 → 0<(C.phase (p.1,s)).2)) :
    ∃ H : DescendingHit (σ*p.1.1) p.1.2 (p.1.2*(1-p.2^2)),
      (H.trajectory H.time).2.2=σ*(-p.1.2*p.2*C.speed p) := by
  let T := σ*C.time p
  let γ : ℝ → PhaseState := fun s =>
    (σ*p.1.1,(C.phase (p.1,σ*s)).1,σ*(C.phase (p.1,σ*s)).2)
  have hclock : σ*T=C.time p := by rcases hσ with rfl|rfl <;> simp [T]
  have hnear (s : ℝ) (hs : s ∈ Icc 0 T) := hNear (σ*s) (by
    have habs : |σ*s|=s := by rcases hσ with rfl|rfl <;> simp [abs_of_nonneg hs.1]
    rw [habs]
    exact hs.2.trans (by rcases hσ with rfl|rfl; simpa [T] using le_abs_self (C.time p)
                         simpa [T] using neg_le_abs (C.time p)))
  have hneg (s : ℝ) (hs : s ∈ Icc 0 T) (hp : 0<s) : (γ s).2.2<0 := by
    have h := hnear s hs
    rcases hσ with rfl|rfl
    · simpa [γ] using h.2.2.1 (by simpa using hp)
    · simpa [γ] using h.2.2.2 (by simpa using hp)
  have hode (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt γ (parameterField (γ s)) s := by
    have hτ : HasDerivAt (fun u : ℝ => σ*u) σ s := by
      simpa only [mul_one,id_eq] using (hasDerivAt_id s).const_mul σ
    have H := (hnear s hs).1.scomp s hτ
    have hX := hasFDerivAt_fst.comp_hasDerivAt s H
    have hV := hasFDerivAt_snd.comp_hasDerivAt s H
    change HasDerivAt (fun u => (C.phase (p.1,σ*u)).1)
      (σ*(vdpField p.1.1 (C.phase (p.1,σ*s))).1) s at hX
    change HasDerivAt (fun u => (C.phase (p.1,σ*u)).2)
      (σ*(vdpField p.1.1 (C.phase (p.1,σ*s))).2) s at hV
    have h := (hasDerivAt_const s (σ*p.1.1)).prodMk (hX.prodMk (hV.const_mul σ))
    convert h using 1
    rcases hσ with rfl|rfl
    · simp [γ,parameterField,vdpField]
    · simp [γ,parameterField,vdpField,sub_eq_add_neg]
  have h0 : γ 0=(σ*p.1.1,p.1.2,0) := by
    have hin := (hNear 0 (by simp)).2.1 rfl
    simp [γ,hin]
  have hx : (γ T).2.1=p.1.2*(1-p.2^2) := by
    simp [γ,hclock,hcoord]
  have hEnd : (γ T).2.2=σ*(-p.1.2*p.2*C.speed p) := by
    simp [γ,hclock,hcoord]
  have hanti : StrictAntiOn (fun s => (γ s).2.1) (Icc 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun s hs => (hode s hs).continuousAt.continuousWithinAt.snd.fst)
    rw [interior_Icc]
    intro s hs
    have h := hasFDerivAt_fst.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s
      (hode s (Ioo_subset_Icc_self hs)))
    change HasDerivAt (fun u => (γ u).2.1) (γ s).2.2 s at h
    rw [h.deriv]
    exact hneg s (Ioo_subset_Icc_self hs) hs.1
  refine ⟨⟨T,γ,ht,(fun s hs => (hode s hs).hasDerivWithinAt),h0,hx,?_,hneg T ⟨ht.le,le_rfl⟩ ht⟩,hEnd⟩
  intro s hs
  rw [← hx]
  exact hanti ⟨hs.1,hs.2.le⟩ ⟨ht.le,le_rfl⟩ hs.2

private theorem firstHitSpeed_eq_of_position {m a t x : ℝ} (hx : x=a*(1-t^2))
    (H : DescendingHit m a x) :
    firstHitSpeed ((m,a),t) = -(H.trajectory H.time).2.2/(a*t) := by
  subst x
  exact firstHitSpeed_eq H

private theorem canonicalSpeed_at_turn (m a : ℝ) (ha : 0<a) :
    ContDiffAt ℝ ω canonicalSpeed ((m,a),0) := by
  obtain ⟨C⟩ := exists_analytic_turn m a ha
  let z₀ : TurnInput := ((m,a),0)
  obtain ⟨δ,hδ,hdep⟩ := Metric.eventually_nhds_iff.mp C.departure
  have hclock : ContinuousAt (fun p : TurnInput => (p.1,C.time p)) z₀ :=
    continuous_fst.continuousAt.prodMk C.timeSmooth.continuousAt
  have hbase : ((z₀.1,C.time z₀) : TurnInput)=z₀ := by rw [C.timeOrigin]
  have hnear : ∀ᶠ p : TurnInput in 𝓝 z₀, dist (p.1,C.time p) z₀ < δ := by
    have h := hclock.tendsto
    rw [hbase] at h
    exact h (ball_mem_nhds _ hδ)
  have hap : ∀ᶠ p : TurnInput in 𝓝 z₀, 0<p.1.2 :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.eventually (eventually_gt_nhds ha)
  apply C.speedSmooth.congr_of_eventuallyEq
  filter_upwards [hnear,C.coordinateIdentity,C.orientation,C.zeroSpeed,hap]
    with p hpnear hcoord hOrient hzero hpos
  have hNear (s : ℝ) (hs : |s|≤|C.time p|) :
      HasDerivAt (fun u => C.phase (p.1,u)) (vdpField p.1.1 (C.phase (p.1,s))) s ∧
      (s=0 → C.phase (p.1,s)=(p.1.2,0)) ∧
      (0<s → (C.phase (p.1,s)).2<0) ∧ (s<0 → 0<(C.phase (p.1,s)).2) := by
    refine hdep (y:=(p.1,s)) ?_
    have hmet : ∀ u : ℝ, dist (p.1,u) z₀ = max (dist p.1 z₀.1) |u| := by
      intro u
      rw [Prod.dist_eq,show z₀.2=(0:ℝ) from rfl,dist_zero_right,Real.norm_eq_abs]
    rw [hmet] at hpnear ⊢
    exact (max_le_max le_rfl hs).trans_lt hpnear
  rcases p with ⟨⟨μ,b⟩,s⟩
  rcases lt_trichotomy 0 s with hs|hs|hs
  · have ht : 0<(1:ℝ)*C.time ((μ,b),s) := by simpa using hOrient.1 hs
    obtain ⟨H,h⟩ := turn_first_hit C (Or.inl rfl) ht hcoord hNear
    have heq := (firstHitSpeed_eq (t:=s) H).trans
      (congrArg (fun v : ℝ => -v/(b*s)) h)
    simp only [one_mul] at heq
    rw [canonicalSpeed,ite_eq_left hs,heq]
    field_simp [hpos.ne',hs.ne']
  · subst s
    simpa [canonicalSpeed] using (hzero rfl).symm
  · have ht : 0<(-1:ℝ)*C.time ((μ,b),s) := by simpa using hOrient.2 hs
    obtain ⟨H,h⟩ := turn_first_hit C (Or.inr rfl) ht hcoord hNear
    have hpos' : b*(1-s^2)=b*(1-(-s)^2) := by rw [neg_sq]
    have heq := (firstHitSpeed_eq_of_position hpos' H).trans
      (congrArg (fun v : ℝ => -v/(b*(-s))) h)
    simp only [neg_mul,one_mul] at heq
    rw [canonicalSpeed,ite_eq_right hs.not_gt,ite_eq_left hs,reflected,heq]
    field_simp [hpos.ne',hs.ne]

theorem canonicalSpeed_smooth (m a : ℝ) (ha : Real.sqrt 3<a) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ω canonicalSpeed ((m,a),t) := by
  have ha' := (Real.sqrt_nonneg 3).trans_lt ha
  rcases eq_or_lt_of_le ht.1 with hz|hp
  · rw [← hz]
    exact canonicalSpeed_at_turn m a ha'
  obtain ⟨S⟩ := exists_normalized_shoot m a ha
  obtain ⟨H,_⟩ := S.exists_first_hit ha' ⟨hp,ht.2⟩
  apply (firstHitSpeed_analytic ha' hp H).congr_of_eventuallyEq
  have h : ∀ᶠ p : TurnInput in 𝓝 ((m,a),t), 0<p.2 :=
    continuous_snd.continuousAt.tendsto.eventually (eventually_gt_nhds hp)
  filter_upwards [h] with p hp'
  simp [canonicalSpeed,hp']

private theorem canonicalSpeed_on_shoot {m a : ℝ} (ha : 0<a) (S : NormalizedShoot m a)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    canonicalSpeed ((m,a),t)=S.u t := by
  rcases eq_or_lt_of_le ht.1 with hz|hp
  · rw [← hz]
    simpa [canonicalSpeed] using S.initial_speed.symm
  · simp only [canonicalSpeed,hp,ite_true]
    exact S.first_hit_speed ha ⟨hp,ht.2⟩

def canonicalFamily : SmoothNormalizedFamily where
  speed := canonicalSpeed
  smooth := canonicalSpeed_smooth
  positive m a ha t ht := by
    obtain ⟨S⟩ := exists_normalized_shoot m a ha
    rw [canonicalSpeed_on_shoot ((Real.sqrt_nonneg 3).trans_lt ha) S t ht]
    exact S.positive t ht
  turn _ _ _ := by simp [canonicalSpeed]
  equation m a ha t ht := by
    obtain ⟨S⟩ := exists_normalized_shoot m a ha
    have h := canonicalSpeed_on_shoot ((Real.sqrt_nonneg 3).trans_lt ha) S
    have hd := timeSlice_derivative ((canonicalSpeed_smooth m a ha t ht).differentiableAt (by simp))
    have hs : timeSlope canonicalSpeed ((m,a),t)=S.du t := by
      have hS := (S.deriv t ht).congr h (h t ht)
      exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)).symm.trans
        (hS.derivWithin (uniqueDiffOn_Icc_zero_one t ht))
    rw [hs,h t ht]
    exact S.equation t ht

#print axioms canonicalSpeed_smooth
#print axioms canonicalFamily

end

end VdPUnimodality
