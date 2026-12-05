import FlowGerm
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option Elab.async false

namespace VdPUnimodality

open Filter Set Metric
open scoped ContDiff Topology

noncomputable section

theorem implicit_scalar_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E × ℝ → ℝ} {x : E} {t c : ℝ}
    (hf : ContDiffAt ℝ ω f (x,t)) (hd : HasDerivAt (fun τ => f (x,τ)) c t)
    (hc : c ≠ 0) :
    ∃ τ : E → ℝ, ContDiffAt ℝ ω τ x ∧ τ x=t ∧ ∀ᶠ y in 𝓝 x, f (y,τ y)=f (x,t) := by
  have hne : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi : HasFDerivAt (fun τ : ℝ => (x,τ)) (ContinuousLinearMap.inr ℝ E ℝ) t := by
    have hlin : HasFDerivAt (ContinuousLinearMap.inr ℝ E ℝ)
        (ContinuousLinearMap.inr ℝ E ℝ) t := ContinuousLinearMap.hasFDerivAt _
    simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
      hlin.const_add (x,(0:ℝ))
  have hd' := (hf.differentiableAt hne).hasFDerivAt.comp t hi
  have h := hd'.unique hd.hasFDerivAt
  have hinv : (fderiv ℝ f (x,t) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    rw [h]
    let u := Units.mk0 c hc
    have he : ContinuousLinearMap.toSpanSingleton ℝ c =
        (ContinuousLinearEquiv.unitsEquivAut ℝ u : ℝ →L[ℝ] ℝ) := by
      apply ContinuousLinearMap.ext
      intro y
      simp [ContinuousLinearEquiv.unitsEquivAut_apply,u,smul_eq_mul]
    rw [he]
    exact ContinuousLinearMap.isInvertible_equiv
  exact ⟨hf.implicitFunction hne hinv,hf.contDiffAt_implicitFunction hne hinv,
    hf.implicitFunction_apply_self hne hinv,hf.eventually_apply_implicitFunction hne hinv⟩

private theorem turn_speed_at_zero {a : ℝ} (ha : 0 < a) :
    a/(a*Real.sqrt ((a/2)/a)) = Real.sqrt 2 := by
  have h : (a/2)/a=(1/2:ℝ) := by field_simp
  have hhalf : 0 < Real.sqrt (1/2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt 2 * Real.sqrt (1/2:ℝ) = 1 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),show (2:ℝ)*(1/2)=1 by norm_num,Real.sqrt_one]
  rw [h,div_eq_iff (mul_pos ha hhalf).ne']
  rw [mul_left_comm,hs,mul_one]

structure AnalyticTurn (m a : ℝ) where
  phase : TurnInput → ℝ × ℝ
  time : TurnInput → ℝ
  speed : TurnInput → ℝ
  phaseSmooth : ContDiffAt ℝ ω phase ((m,a),0)
  timeSmooth : ContDiffAt ℝ ω time ((m,a),0)
  speedSmooth : ContDiffAt ℝ ω speed ((m,a),0)
  timeOrigin : time ((m,a),0)=0
  speedOrigin : speed ((m,a),0)=Real.sqrt 2
  coordinateIdentity : ∀ᶠ p in 𝓝 ((m,a),0),
    phase (p.1,time p) = (p.1.2*(1-p.2^2),-p.1.2*p.2*speed p)
  zeroSpeed : ∀ᶠ p in 𝓝 ((m,a),0), p.2=0 → speed p=Real.sqrt 2
  equation : ∀ᶠ p in 𝓝 ((m,a),0),
    HasDerivAt (fun τ => phase (p.1,τ))
      (vdpField p.1.1 (phase (p.1,time p))) (time p)
  orientation : ∀ᶠ p in 𝓝 ((m,a),0),
    (0<p.2 → 0<time p) ∧ (p.2<0 → time p<0)
  departure : ∀ᶠ p in 𝓝 ((m,a),0),
    HasDerivAt (fun τ => phase (p.1,τ)) (vdpField p.1.1 (phase p)) p.2 ∧
      (p.2=0 → phase p=(p.1.2,0)) ∧
      (0<p.2 → (phase p).2<0) ∧ (p.2<0 → 0<(phase p).2)

/-- The singular normalized coordinate has an analytic extension across the
initial turn. This is a germ of the actual van der Pol flow. -/
theorem exists_analytic_turn (m a : ℝ) (ha : 0 < a) : Nonempty (AnalyticTurn m a) := by
  obtain ⟨r,e,hr,he,F,hc,h0,hm,hd⟩ := joint_local_flow (m,a,0)
  obtain ⟨R,K,hR,hK,hR0,hK0,hFact⟩ := analytic_turn_factors hr he hc h0 hm hd
  let z₀ : TurnInput := ((m,a),0)
  let ζ : TurnInput → ℝ := fun p => Real.sqrt (R p/p.1.2)
  have hr0 : 0 < R z₀/a := by
    change 0 < R ((m,a),0)/a
    rw [hR0]
    positivity
  have hRat : ContDiffAt ℝ ω (fun p : TurnInput => R p/p.1.2) z₀ :=
    hR.div contDiffAt_fst.snd ha.ne'
  have hζ : ContDiffAt ℝ ω ζ z₀ := (Real.contDiffAt_sqrt hr0.ne').comp z₀ hRat
  have hζ0 : 0 < ζ z₀ := Real.sqrt_pos.mpr hr0
  let efn : TurnInput × ℝ → ℝ := fun p => p.2*ζ (p.1.1,p.2)-p.1.2
  have hpair : ContDiffAt ℝ ω (fun p : TurnInput × ℝ => (p.1.1,p.2)) (z₀,0) :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  have hζc : ContDiffAt ℝ ω (fun p : TurnInput × ℝ => ζ (p.1.1,p.2)) (z₀,0) :=
    ContDiffAt.comp (g:=ζ) (f:=fun p : TurnInput × ℝ => (p.1.1,p.2)) (z₀,0) hζ hpair
  have hef : ContDiffAt ℝ ω efn (z₀,0) :=
    (contDiffAt_snd.mul hζc).sub contDiffAt_fst.snd
  have hline : DifferentiableAt ℝ (fun τ => ζ ((m,a),τ)) 0 :=
    (hζ.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hder : HasDerivAt (fun τ => efn (z₀,τ)) (ζ z₀) 0 := by
    have h := (hasDerivAt_id' (0:ℝ)).fun_mul hline.hasDerivAt
    simpa only [efn, z₀, one_mul, zero_mul, add_zero,sub_zero] using h
  obtain ⟨τ,hτ,hτ0,hτeq⟩ := implicit_scalar_time hef hder hζ0.ne'
  let g : TurnInput → TurnInput := fun p => (p.1,τ p)
  have hg0 : g z₀=z₀ := by simp [g,z₀,hτ0]
  have hg : ContDiffAt ℝ ω g z₀ := contDiffAt_fst.prodMk hτ
  have hg' : Tendsto g (𝓝 z₀) (𝓝 z₀) := by simpa only [hg0] using hg.continuousAt.tendsto
  let U : TurnInput → ℝ := fun p => K (g p)/(p.1.2*ζ (g p))
  have hK' : ContDiffAt ℝ ω (fun p => K (g p)) z₀ :=
    (show ContDiffAt ℝ ω K (g z₀) by rwa [hg0]).comp z₀ hg
  have hζ' : ContDiffAt ℝ ω (fun p => ζ (g p)) z₀ :=
    (show ContDiffAt ℝ ω ζ (g z₀) by rwa [hg0]).comp z₀ hg
  have hnz : (z₀.1.2*ζ (g z₀)) ≠ 0 := by rw [hg0]; exact (mul_pos ha hζ0).ne'
  have hU : ContDiffAt ℝ ω U z₀ := hK'.div (contDiffAt_fst.snd.mul hζ') hnz
  have hU0 : U z₀ = Real.sqrt 2 := by
    unfold U
    rw [hg0]
    change K ((m,a),0)/(a*Real.sqrt (R ((m,a),0)/a))=Real.sqrt 2
    rw [hR0,hK0]
    exact turn_speed_at_zero ha
  let P : TurnInput → ℝ × ℝ := fun p => (F (turnInput p)).2
  have hP : ContDiffAt ℝ ω P z₀ :=
    ((smooth_at_departure hr he hc h0 hm hd).comp z₀ (by unfold turnInput; fun_prop)).snd
  have hT : ∀ᶠ p in 𝓝 z₀, τ p*ζ (g p)=p.2 := by
    filter_upwards [hτeq] with p hp
    have heq : efn (z₀,0)=0 := by simp [efn,z₀]
    exact sub_eq_zero.mp (hp.trans heq)
  have hRat' : ∀ᶠ p in 𝓝 z₀, 0 < R (g p)/(g p).1.2 :=
    hg'.eventually (hRat.continuousAt.tendsto.eventually (eventually_gt_nhds hr0))
  have ha' : ∀ᶠ p in 𝓝 z₀, 0 < p.1.2 :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.eventually (eventually_gt_nhds ha)
  have hdom : closedBall (m,a,0) r ×ˢ Ioo (-e) e ∈ 𝓝 (turnInput z₀) := by
    have hv : turnInput z₀ ∈ ball (m,a,0) r ×ˢ Ioo (-e) e :=
      ⟨mem_ball_self hr,by change -e < 0 ∧ (0:ℝ) < e; exact ⟨by linarith,he⟩⟩
    exact Filter.mem_of_superset ((isOpen_ball.prod isOpen_Ioo).mem_nhds hv)
      (fun p hp => ⟨ball_subset_closedBall hp.1,hp.2⟩)
  have hi : Tendsto turnInput (𝓝 z₀) (𝓝 (turnInput z₀)) :=
    (show Continuous turnInput from by unfold turnInput; fun_prop).continuousAt.tendsto
  refine ⟨⟨P,τ,U,hP,hτ,hU,hτ0,hU0,?_,?_,?_,?_,?_⟩⟩
  · filter_upwards [hT,hRat',ha',hg'.eventually hFact] with p ht hpos ha₁ hf
    have hz₁ : 0 < ζ (g p) := Real.sqrt_pos.mpr hpos
    have hz₂ : (ζ (g p))^2 = R (g p)/p.1.2 := Real.sq_sqrt hpos.le
    have hR' : R (g p) = p.1.2*(ζ (g p))^2 := by rw [hz₂]; field_simp
    change (F (turnInput (g p))).2 = _
    rw [hf.1]
    apply Prod.ext
    · change p.1.2-(τ p)^2*R (g p)=p.1.2*(1-p.2^2)
      rw [hR',← ht]
      ring
    · change -(τ p*K (g p)) = -p.1.2*p.2*(K (g p)/(p.1.2*ζ (g p)))
      rw [← ht]
      field_simp
  · filter_upwards [hT,hRat',ha',hg'.eventually hFact] with p ht hpos ha₁ hf hp
    have hz₁ : 0 < ζ (g p) := Real.sqrt_pos.mpr hpos
    have ht0 : τ p=0 := (mul_eq_zero.mp (ht.trans hp)).resolve_right hz₁.ne'
    obtain ⟨hR',hK'⟩ := hf.2 ht0
    unfold U ζ
    rw [hK',hR']
    exact turn_speed_at_zero ha₁
  · have hxy : Tendsto (turnInput ∘ g) (𝓝 z₀) (𝓝 (turnInput z₀)) := hi.comp hg'
    filter_upwards [hxy.eventually hdom] with p hp
    exact hd (p.1.1,p.1.2,0) hp.1 (τ p) hp.2
  · filter_upwards [hT,hRat'] with p ht hpos
    have hz : 0 < ζ (g p) := Real.sqrt_pos.mpr hpos
    constructor
    · intro hp
      rw [← ht] at hp
      exact pos_of_mul_pos_left hp hz.le
    · intro hp
      by_contra! h
      rw [← ht] at hp
      exact (not_lt_of_ge (mul_nonneg h hz.le)) hp
  · have hKp : ∀ᶠ p in 𝓝 z₀, 0 < K p :=
      hK.continuousAt.tendsto.eventually (eventually_gt_nhds (by rw [hK0]; exact ha))
    filter_upwards [hi.eventually hdom,hFact,hKp] with p hp hf hK'
    refine ⟨hd _ hp.1 _ hp.2,?_,?_,?_⟩
    · intro ht
      have hInit := h0 (p.1.1,p.1.2,0)
        (show (p.1.1,p.1.2,0) ∈ closedBall (m,a,0) r from hp.1)
      change (F ((p.1.1,p.1.2,0),p.2)).2 = _
      rw [ht,hInit]
    · intro ht
      change ((F (turnInput p)).2).2 < 0
      rw [hf.1]
      exact neg_lt_zero.mpr (mul_pos ht hK')
    · intro ht
      change 0 < ((F (turnInput p)).2).2
      rw [hf.1]
      exact neg_pos.mpr (mul_neg_of_neg_of_pos ht hK')

#print axioms implicit_scalar_time
#print axioms exists_analytic_turn

end

end VdPUnimodality
