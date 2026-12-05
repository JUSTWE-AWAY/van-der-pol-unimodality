import FirstHitShooting
import NormalizedTurn

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace VdPUnimodality

open Filter Set Metric
open scoped Topology ContDiff

noncomputable section

private def sectionPosition (p : TurnInput) : ℝ := p.1.2*(1-p.2^2)

private def turningPoint (p : TurnInput) : PhaseState := (p.1.1,p.1.2,0)

private theorem turningPoint_smooth : ContDiff ℝ ω turningPoint := by
  unfold turningPoint
  fun_prop

private theorem distance_position_le (x y : PhaseState) :
    dist x.2.1 y.2.1 ≤ dist x y := by
  have h : dist x.2.1 y.2.1 ≤ dist x.2 y.2 := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  rw [Prod.dist_eq]
  exact h.trans (le_max_right _ _)

/-- Transversality and uniform tracking before the event give a joint
analytic germ of the speed at the actual first hit. -/
theorem firstHitSpeed_analytic {m a t : ℝ} (ha : 0<a) (ht : 0<t)
    (H : DescendingHit m a (a*(1-t^2))) :
    ContDiffAt ℝ ω firstHitSpeed ((m,a),t) := by
  let z₀ : TurnInput := ((m,a),t)
  let γ := H.trajectory
  let T := H.time
  let x₀ := sectionPosition z₀
  have hT : 0<T := H.time_pos
  obtain ⟨B⟩ := exists_analytic_flow_box (γ T)
  have hz : γ T ∈ ball (γ T) B.radius := mem_ball_self B.radius_pos
  have hzero : (0:ℝ) ∈ Ioo (-B.duration) B.duration :=
    ⟨neg_lt_zero.mpr B.duration_pos,B.duration_pos⟩
  have hv : (B.flow (γ T,0)).2.2<0 := by rw [B.initial _ hz]; exact H.velocity
  have hE : ∀ᶠ p in 𝓝 (γ T,(0:ℝ)),
      p.1 ∈ ball (γ T) B.radius ∧ p.2 ∈ Ioo (-B.duration) B.duration ∧ (B.flow p).2.2<0 := by
    have hnear := (isOpen_ball.prod isOpen_Ioo).mem_nhds (show
      (γ T,(0:ℝ)) ∈ ball (γ T) B.radius ×ˢ Ioo (-B.duration) B.duration from ⟨hz,hzero⟩)
    have hvel := (B.smooth _ hz _ hzero).continuousAt.snd.snd.tendsto.eventually (eventually_lt_nhds hv)
    filter_upwards [hnear,hvel] with p hp hv'
    exact ⟨hp.1,hp.2,hv'⟩
  obtain ⟨δ,hδ,hlocal⟩ := Metric.eventually_nhds_iff.mp hE
  have hloc (q : PhaseState) (τ : ℝ) (hq : dist q (γ T)<δ) (hτ : |τ|<δ) :
      q ∈ ball (γ T) B.radius ∧ τ ∈ Ioo (-B.duration) B.duration ∧ (B.flow (q,τ)).2.2<0 := by
    refine hlocal (y:=(q,τ)) ?_
    rw [Prod.dist_eq,max_lt_iff,dist_zero_right,Real.norm_eq_abs]
    exact ⟨hq,hτ⟩
  have hγc : ContinuousOn γ (Icc 0 T) := fun s hs => (H.curve s hs).continuousWithinAt
  have hEndNear : {s | dist (γ s) (γ T)<δ/2} ∈ 𝓝[Icc 0 T] T :=
    (hγc T ⟨hT.le,le_rfl⟩).tendsto (ball_mem_nhds _ (div_pos hδ two_pos))
  obtain ⟨V,hV,hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hEndNear
  obtain ⟨ε,hε,hVball⟩ := Metric.mem_nhds_iff.mp hV
  let r := min (T/2) (min (ε/2) (δ/4))
  have hr0 : 0<r := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hrT : r<T := (min_le_left _ _).trans_lt (by linarith)
  have hrε : r<ε :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hrδ : r<δ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  let L := T-r
  have hL : 0<L := sub_pos.mpr hrT
  have hLT : L<T := sub_lt_self _ hr0
  have hL_in : L ∈ Icc (0:ℝ) T := ⟨hL.le,hLT.le⟩
  have hdistL : dist L T < ε := by rw [Real.dist_eq,show L-T = -r by unfold L; ring,abs_neg,abs_of_pos hr0]; exact hrε
  have hγL : dist (γ L) (γ T)<δ/2 := hVsub ⟨hVball hdistL,hL_in⟩
  obtain ⟨P,hP,hP0,hTrack⟩ := finite_analytic_tracking hL.le
    (H.curve.mono (Icc_subset_Icc_right hLT.le))
  rw [H.start] at hP hP0 hTrack
  have hPbase : P (turningPoint z₀)=γ L := hP0
  have hdistP : dist (P (turningPoint z₀)) (γ T)<δ := by
    rw [hPbase]
    exact hγL.trans (by linarith)
  obtain ⟨hPball,hrange,hnegative⟩ := hloc _ r hdistP (by rwa [abs_of_pos hr0])
  let Y : TurnInput × ℝ → PhaseState := fun q => B.flow (P (turningPoint q.1),q.2)
  have hYS : ContDiffAt ℝ ω Y (z₀,r) :=
    (B.smooth _ hPball r hrange).comp (z₀,r)
      (((hP.comp z₀ turningPoint_smooth.contDiffAt).comp (z₀,r) contDiffAt_fst).prodMk contDiffAt_snd)
  have hYd : HasDerivAt (fun τ => Y (z₀,τ)) (parameterField (Y (z₀,r))) r :=
    B.formula _ hPball r hrange
  have hsec : ContDiff ℝ ω sectionPosition := by unfold sectionPosition; fun_prop
  let E : TurnInput × ℝ → ℝ := fun q => (Y q).2.1-sectionPosition q.1
  have hE_s : ContDiffAt ℝ ω E (z₀,r) := hYS.snd.fst.sub (hsec.contDiffAt.comp (z₀,r) contDiffAt_fst)
  have hE_der : HasDerivAt (fun τ => E (z₀,τ)) (Y (z₀,r)).2.2 r := by
    exact (hasFDerivAt_fst.comp_hasDerivAt r (hasFDerivAt_snd.comp_hasDerivAt r hYd)).sub_const x₀
  have hR : T-L=r := by unfold L; ring
  have hγLbox : γ L ∈ ball (γ T) B.radius := hPbase ▸ hPball
  have hbase := B.arc hγLbox (s:=L) (t:=T) (by simpa only [hR] using hrange.2)
  have hleft : B.flow (γ L,L-L)=γ L := by rw [sub_self]; exact B.initial _ hγLbox
  have hmatch := finite_arc_unique hLT.le hbase (H.curve.mono (Icc_subset_Icc_left hL.le)) hleft
  have hYbase : Y (z₀,r)=γ T := by
    have h := hmatch (show T ∈ Icc L T from ⟨hLT.le,le_rfl⟩)
    simpa only [Y,hPbase,hR] using h
  have hE0 : E (z₀,r)=0 := by
    unfold E
    rw [hYbase]
    exact sub_eq_zero.mpr H.position
  obtain ⟨τ,hτ,hτ0,hτeq⟩ := implicit_scalar_time hE_s hE_der hnegative.ne
  let Z : TurnInput→PhaseState := fun p => Y (p,τ p)
  let speed : TurnInput→ℝ := fun p => -(Z p).2.2/(p.1.2*p.2)
  have hZ : ContDiffAt ℝ ω Z z₀ := by
    have h : ContDiffAt ℝ ω Y (z₀,τ z₀) := by rwa [hτ0]
    exact h.comp z₀ (g:=Y) (f:=fun p : TurnInput => (p,τ p))
      (contDiffAt_id.prodMk hτ)
  have hS : ContDiffAt ℝ ω speed z₀ :=
    hZ.snd.snd.neg.div (contDiffAt_fst.snd.mul contDiffAt_snd) (mul_ne_zero ha.ne' ht.ne')
  have hP_near : ∀ᶠ p in 𝓝 z₀, dist (P (turningPoint p)) (γ T)<δ :=
    (hP.comp z₀ turningPoint_smooth.contDiffAt).continuousAt.tendsto.eventually
      (isOpen_ball.mem_nhds (show P (turningPoint z₀) ∈ ball (γ T) δ from hdistP))
  have htime0 : ∀ᶠ p in 𝓝 z₀, 0<τ p :=
    hτ.continuousAt.tendsto.eventually (eventually_gt_nhds (by rwa [hτ0]))
  have htime1 : ∀ᶠ p in 𝓝 z₀, τ p<δ :=
    hτ.continuousAt.tendsto.eventually (eventually_lt_nhds (by rwa [hτ0]))
  obtain ⟨s,hs,hmin⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=L)).exists_isMinOn
    ⟨0,le_rfl,hL.le⟩ ((hγc.mono (Icc_subset_Icc_right hLT.le)).snd.fst)
  have hx : x₀<(γ s).2.1 := H.strictBefore s ⟨hs.1,hs.2.trans_lt hLT⟩
  let eps := ((γ s).2.1-x₀)/3
  have heps : 0<eps := by unfold eps; linarith
  have hclose : ∀ᶠ p in 𝓝 z₀,
      ∃ η : ℝ→PhaseState, IsIntegralCurveOn η (fun _ => parameterField) (Icc 0 L) ∧
        η 0=turningPoint p ∧ η L=P (turningPoint p) ∧
        ∀ s ∈ Icc 0 L, dist (η s) (γ s)<eps := by
    have hturn : Tendsto turningPoint (𝓝 z₀) (𝓝 (m,a,0)) :=
      turningPoint_smooth.continuous.continuousAt.tendsto
    exact hturn.eventually (hTrack eps heps)
  have hxnear : ∀ᶠ p in 𝓝 z₀, dist (sectionPosition p) x₀<eps :=
    hsec.continuous.continuousAt.tendsto (ball_mem_nhds _ heps)
  apply hS.congr_of_eventuallyEq
  filter_upwards [hτeq,hP_near,htime0,htime1,hclose,hxnear] with p hp hpvel htp htδ hη hsec'
  obtain ⟨η,hηode,hη0,hηL,hηclose⟩ := hη
  let b := L+τ p
  have hb : L<b := lt_add_of_pos_right L htp
  have h0b := hL.trans hb
  have hpos : (Z p).2.1=sectionPosition p := sub_eq_zero.mp (hp.trans hE0)
  have hloc' (d : ℝ) (hd : d ∈ Icc (0:ℝ) (τ p)) :=
    hloc (P (turningPoint p)) d hpvel (by rw [abs_of_nonneg hd.1]; exact hd.2.trans_lt htδ)
  have hPbox' := (hloc' 0 ⟨le_rfl,htp.le⟩).1
  let ξ := fun s => B.flow (P (turningPoint p),s-L)
  have hBL : b-L=τ p := by unfold b; ring
  have hξ := B.arc hPbox' (s:=L) (t:=b) (by rw [hBL]; exact (hloc' _ ⟨htp.le,le_rfl⟩).2.1.2)
  have hξb : ξ b=Z p := by rw [show ξ b=B.flow (P (turningPoint p),b-L) from rfl,hBL]
  have hξL : η L=ξ L := by
    unfold ξ
    rw [sub_self,B.initial _ hPbox',hηL]
  have hstrict : StrictAntiOn (fun s => (ξ s).2.1) (Icc L b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun s hs => (hξ s hs).continuousWithinAt.snd.fst)
    rw [interior_Icc]
    intro s hs
    have hder := (hξ s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hxd := hasFDerivAt_fst.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s hder)
    change HasDerivAt (fun u => (ξ u).2.1) (ξ s).2.2 s at hxd
    rw [hxd.deriv]
    exact (hloc' (s-L) ⟨sub_nonneg.mpr hs.1.le,by rw [← hBL]; exact sub_le_sub_right hs.2.le _⟩).2.2
  classical
  let γ' := (Iic L).piecewise η ξ
  have hγb : γ' b = Z p := (piecewise_eq_of_notMem (s:=Iic L) η ξ hb.not_ge).trans hξb
  let hhit : DescendingHit p.1.1 p.1.2 (sectionPosition p) := by
    refine ⟨b,γ',h0b,integralCurveOn_piecewise hL.le hb.le hηode hξ hξL,?_,?_,?_,?_⟩
    · exact (piecewise_eq_of_mem (s:=Iic L) η ξ hL.le).trans hη0
    · rw [hγb,hpos]
    · intro u hu
      rcases le_or_gt u L with hu' | hu'
      · unfold γ'
        rw [piecewise_eq_of_mem (s:=Iic L) η ξ hu']
        have hme : u ∈ Icc (0:ℝ) L := ⟨hu.1,hu'⟩
        have hg : (γ s).2.1 ≤ (γ u).2.1 := hmin hme
        have hd := (distance_position_le (η u) (γ u)).trans_lt (hηclose u hme)
        rw [Real.dist_eq] at hd hsec'
        have hd' := (abs_lt.mp hd).1
        have hs' := (abs_lt.mp hsec').2
        unfold eps at *
        linarith only [hd',hs',hg,hx]
      · unfold γ'
        rw [piecewise_eq_of_notMem (s:=Iic L) η ξ hu'.not_ge,←hpos,←hξb]
        exact hstrict ⟨hu'.le,hu.2.le⟩ ⟨hb.le,le_rfl⟩ hu.2
    · rw [hγb]
      exact (hloc' _ ⟨htp.le,le_rfl⟩).2.2
  have h := firstHitSpeed_eq (m:=p.1.1) (a:=p.1.2) (t:=p.2) hhit
  have hp_eta : ((p.1.1,p.1.2),p.2)=p := by rcases p with ⟨⟨_,_⟩,_⟩; rfl
  rw [hp_eta] at h
  change _ = -(γ' b).2.2/(p.1.2*p.2) at h
  rw [hγb] at h
  exact h

#print axioms firstHitSpeed_analytic

end

end VdPUnimodality
