import FlowGerm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.UniformSpace.HeineCantor

set_option Elab.async false

namespace VdPUnimodality

open Filter Set Metric
open scoped ContDiff Topology Uniformity

noncomputable section

abbrev PhaseState := ℝ × (ℝ × ℝ)

structure AnalyticFlowBox (q : PhaseState) where
  radius : ℝ
  duration : ℝ
  radius_pos : 0 < radius
  duration_pos : 0 < duration
  flow : PhaseState × ℝ → PhaseState
  smooth : ∀ z ∈ ball q radius, ∀ t ∈ Ioo (-duration) duration, ContDiffAt ℝ ω flow (z,t)
  initial : ∀ z ∈ ball q radius, flow (z,0)=z
  formula : ∀ z ∈ ball q radius, ∀ t ∈ Ioo (-duration) duration,
    HasDerivAt (fun x => flow (z,x)) (parameterField (flow (z,t))) t

theorem exists_analytic_flow_box (q : PhaseState) : Nonempty (AnalyticFlowBox q) := by
  obtain ⟨r,e,hr,he,F,hc,h0,hm,hd⟩ := joint_local_flow q
  have H := (smooth_at_departure hr he hc h0 hm hd).analyticAt.eventually_analyticAt
  obtain ⟨δ,hδ,hD⟩ := Metric.eventually_nhds_iff.mp H
  let r' := min r (δ/2)
  let e' := min e (δ/2)
  have hr' : 0 < r' := lt_min hr (by linarith)
  have he' : 0 < e' := lt_min he (by linarith)
  refine ⟨⟨r',e',hr',he',F,?_,?_,?_⟩⟩
  · intro z hz t ht
    have hc' : dist z q < δ := (show dist z q < r' from hz).trans_le
      ((min_le_right _ _).trans (by linarith))
    have ht' : dist t (0:ℝ) < δ := by
      rw [dist_zero_right,Real.norm_eq_abs]
      exact (abs_lt.mpr ht).trans_le ((min_le_right _ _).trans (by linarith))
    have h : (z,t) ∈ ball (q,0) δ := by
      change dist (z,t) (q,0) < δ
      rw [Prod.dist_eq,max_lt_iff]
      exact ⟨hc',ht'⟩
    exact (hD h).contDiffAt
  · intro z hz
    exact h0 z ((show dist z q < r' from hz).le.trans (min_le_left _ _))
  · intro z hz t ht
    have hz' : z ∈ closedBall q r := (show dist z q < r' from hz).le.trans (min_le_left _ _)
    have ht' : t ∈ Ioo (-e) e := ⟨(neg_le_neg (min_le_left _ _)).trans_lt ht.1,
      ht.2.trans_le (min_le_left _ _)⟩
    have hfirst : (fun s => (F (z,s)).1) =ᶠ[𝓝 t] fun _ => z.1 :=
      eventually_of_mem (Icc_mem_nhds ht'.1 ht'.2) (hm z hz')
    have hF := ((hasDerivAt_const t z.1).congr_of_eventuallyEq hfirst).prodMk (hd z hz' t ht')
    change HasDerivAt (fun s => F (z,s)) (0,vdpField z.1 (F (z,t)).2) t at hF
    unfold parameterField
    rwa [hm z hz' t (Ioo_subset_Icc_self ht')]

private theorem field_lipschitz_in_ball {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : NNReal, LipschitzOnWith K parameterField (closedBall (0:PhaseState) R) := by
  have H := parameterField_smooth.continuous_fderiv (by simp)
  obtain ⟨q,_,hq⟩ := (isCompact_closedBall (0:PhaseState) R).exists_isMaxOn
    ⟨0,mem_closedBall_self hR⟩ H.nnNorm.continuousOn
  exact ⟨_,(convex_closedBall _ _).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun q _ => (parameterField_smooth.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt)
    (fun _ hx => hq hx)⟩

theorem finite_arc_unique {γ η : ℝ→PhaseState} {l r : ℝ} (hl : l ≤ r)
    (hg : IsIntegralCurveOn γ (fun _ => parameterField) (Icc l r))
    (he : IsIntegralCurveOn η (fun _ => parameterField) (Icc l r))
    (h0 : γ l=η l) : EqOn γ η (Icc l r) := by
  have hgc : ContinuousOn γ (Icc l r) := fun s hs => (hg s hs).continuousWithinAt
  have hec : ContinuousOn η (Icc l r) := fun s hs => (he s hs).continuousWithinAt
  have hn : (Icc l r).Nonempty := ⟨l,le_rfl,hl⟩
  obtain ⟨a,_,ha⟩ := (isCompact_Icc (a:=l) (b:=r)).exists_isMaxOn hn hgc.norm
  obtain ⟨b,_,hb⟩ := (isCompact_Icc (a:=l) (b:=r)).exists_isMaxOn hn hec.norm
  let R := max ‖γ a‖ ‖η b‖
  obtain ⟨K,hK⟩ := field_lipschitz_in_ball (show 0≤R from (norm_nonneg _).trans (le_max_left _ _))
  have hmem (s : ℝ) (hs : s ∈ Ico l r) : Icc l r ∈ 𝓝[≥] s :=
    Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)
  refine ODE_solution_unique_of_mem_Icc_right
    (s:=fun _ => closedBall (0:PhaseState) R) (v:=fun _ => parameterField)
    (fun _ _ => hK) hgc
    (fun s hs => (hg s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (hmem s hs))
    (fun s hs => ?_) hec
    (fun s hs => (he s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (hmem s hs))
    (fun s hs => ?_) h0
  · change dist (γ s) 0 ≤ R
    rw [dist_zero_right]
    exact (ha (Ico_subset_Icc_self hs)).trans (le_max_left _ _)
  · change dist (η s) 0 ≤ R
    rw [dist_zero_right]
    exact (hb (Ico_subset_Icc_self hs)).trans (le_max_right _ _)

def AnalyticEndpoint (q q₁ : PhaseState) (t : ℝ) : Prop :=
  ∃ P : PhaseState → PhaseState, ContDiffAt ℝ ω P q ∧ P q=q₁ ∧
    ∀ᶠ x in 𝓝 q, ∃ γ : ℝ→PhaseState, IsIntegralCurveOn γ (fun _ => parameterField) (Icc 0 t) ∧
      γ 0=x ∧ γ t=P x

def AnalyticTracking (γ : ℝ→PhaseState) (t : ℝ) : Prop :=
  ∃ P : PhaseState → PhaseState, ContDiffAt ℝ ω P (γ 0) ∧ P (γ 0)=γ t ∧
    ∀ ε > 0, ∀ᶠ x in 𝓝 (γ 0), ∃ η : ℝ→PhaseState,
      IsIntegralCurveOn η (fun _ => parameterField) (Icc 0 t) ∧ η 0=x ∧ η t=P x ∧
      ∀ s ∈ Icc 0 t, dist (η s) (γ s)<ε

private theorem empty_endpoint (γ : ℝ → PhaseState) : AnalyticTracking γ 0 := by
  refine ⟨id,contDiffAt_id,rfl,?_⟩
  intro ε hε
  filter_upwards [ball_mem_nhds (γ 0) hε] with x hx
  refine ⟨fun _ => x,?_,rfl,rfl,?_⟩
  · intro t ht
    have h : t = 0 := le_antisymm ht.2 ht.1
    subst t
    change HasDerivWithinAt (fun _ : ℝ => x) (parameterField x) (Icc 0 0) 0
    rw [Icc_self]
    apply HasFDerivWithinAt.of_not_accPt
    rw [accPt_iff_clusterPt,inf_principal]
    simp [ClusterPt]
  · intro t ht
    have h : t = 0 := le_antisymm ht.2 ht.1
    subst t
    exact hx

theorem AnalyticFlowBox.arc {q z : PhaseState} (B : AnalyticFlowBox q)
    (hz : z ∈ ball q B.radius) {s t : ℝ} (ht : t-s<B.duration) :
    IsIntegralCurveOn (fun x => B.flow (z,x-s)) (fun _ => parameterField) (Icc s t) := by
  intro x hx
  have hx' : x-s ∈ Ioo (-B.duration) B.duration :=
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr B.duration_pos) (sub_nonneg.mpr hx.1),
      (sub_le_sub_right hx.2 _).trans_lt ht⟩
  have h := (B.formula z hz (x-s) hx').scomp x ((hasDerivAt_id' x).sub_const s)
  simpa only [Function.comp_def, one_smul] using h.hasDerivWithinAt

private theorem append_endpoint {γ : ℝ→PhaseState} {c : PhaseState} {s t : ℝ}
    (hs : 0≤s) (hst : s≤t)
    (hγ : IsIntegralCurveOn γ (fun _ => parameterField) (Icc s t))
    (h : AnalyticTracking γ s) (B : AnalyticFlowBox c)
    (hz : γ s ∈ ball c B.radius) (hd : t-s<B.duration) :
    AnalyticTracking γ t := by
  obtain ⟨P,hP,hq,hA⟩ := h
  let q := γ 0
  let Q := fun x => B.flow (P x,t-s)
  have hdom : t-s ∈ Ioo (-B.duration) B.duration :=
    ⟨(neg_lt_zero.mpr B.duration_pos).trans_le (sub_nonneg.mpr hst),hd⟩
  have hPbox : P q ∈ ball c B.radius := hq.symm ▸ hz
  have hQ : ContDiffAt ℝ ω Q q :=
    (B.smooth (P q) hPbox (t-s) hdom).comp q (hP.prodMk contDiffAt_const)
  have hBase := B.arc hz hd
  have hBase0 : B.flow (γ s,s-s)=γ s := by simpa only [sub_self] using B.initial _ hz
  have hValue := finite_arc_unique hst hBase hγ hBase0
  refine ⟨Q,hQ,?_ ,?_⟩
  · unfold Q
    rw [hq]
    exact hValue ⟨hst,le_rfl⟩
  · intro ε hε
    have hNear : ∀ᶠ x in 𝓝 q, P x ∈ ball c B.radius :=
      hP.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds hPbox)
    have hCo : ContinuousOn B.flow (ball c B.radius ×ˢ Icc (0:ℝ) (t-s)) := by
      intro y hy
      have hY : y.2 ∈ Ioo (-B.duration) B.duration :=
        ⟨(neg_lt_zero.mpr B.duration_pos).trans_le hy.2.1,hy.2.2.trans_lt hd⟩
      exact (B.smooth y.1 hy.1 y.2 hY).continuousAt.continuousWithinAt
    have hu : {p : PhaseState × PhaseState | dist p.1 p.2 < ε} ∈ 𝓤 PhaseState :=
      dist_mem_uniformity hε
    obtain ⟨U,hU,huF⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=t-s)).mem_uniformity_of_prod
      (f:=fun z r => B.flow (z,r)) hCo hPbox hu
    rw [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hPbox)] at hU
    have hE : ∀ᶠ x in 𝓝 q, P x ∈ U := hP.continuousAt.tendsto.eventually hU
    filter_upwards [hNear,hA ε hε,hE] with x hx hA' hUE
    obtain ⟨η,hη,h0,h1,hηE⟩ := hA'
    let ξ := fun u => B.flow (P x,u-s)
    have hξ := B.arc hx hd
    have hjoin : η s=ξ s := by simp [ξ,h1,B.initial _ hx]
    classical
    let ψ := (Iic s).piecewise η ξ
    refine ⟨ψ,integralCurveOn_piecewise hs hst hη hξ hjoin,?_,?_,?_⟩
    · exact (piecewise_eq_of_mem (s:=Iic s) η ξ hs).trans h0
    · rcases hst.eq_or_lt with heq | hlt
      · subst t
        exact (piecewise_eq_of_mem (s:=Iic s) η ξ (mem_Iic.mpr le_rfl)).trans hjoin
      · exact piecewise_eq_of_notMem (s:=Iic s) η ξ hlt.not_ge
    · intro y hy
      by_cases ht : y≤s
      · unfold ψ
        rw [piecewise_eq_of_mem (s:=Iic s) η ξ ht]
        exact hηE y ⟨hy.1,ht⟩
      · unfold ψ
        rw [piecewise_eq_of_notMem (s:=Iic s) η ξ ht]
        have hy' : y ∈ Icc s t := ⟨le_of_not_ge ht,hy.2⟩
        rw [←hValue hy']
        change dist (B.flow (P x,y-s)) (B.flow (γ s,y-s))<ε
        rw [← hq]
        exact huF (P x) hUE (y-s) ⟨sub_nonneg.mpr hy'.1,sub_le_sub_right hy'.2 _⟩

/-- A finite solution of the parameter-augmented van der Pol equation
has analytic dependence of its endpoint on initial conditions. Local
analytic boxes are continued along the given trajectory. -/
theorem finite_analytic_tracking {γ : ℝ→PhaseState} {T : ℝ} (hT : 0≤T)
    (hγ : IsIntegralCurveOn γ (fun _ => parameterField) (Icc 0 T)) :
    AnalyticTracking γ T := by
  let S : Set ℝ := {t | t ∈ Icc 0 T ∧ AnalyticTracking γ t}
  have h0 : (0:ℝ) ∈ S := ⟨⟨le_rfl,hT⟩,empty_endpoint _⟩
  have hB : BddAbove S := ⟨T,fun _ ht => ht.1.2⟩
  let c := sSup S
  have hc : c ∈ Icc (0:ℝ) T :=
    ⟨le_csSup hB h0,csSup_le ⟨0,h0⟩ (fun _ ht => ht.1.2)⟩
  obtain ⟨B⟩ := exists_analytic_flow_box (γ c)
  have hc' : ContinuousWithinAt γ (Icc 0 T) c := (hγ c hc).continuousWithinAt
  have hγNear : {t | γ t ∈ ball (γ c) B.radius} ∈ 𝓝[Icc 0 T] c :=
    hc'.tendsto (ball_mem_nhds _ B.radius_pos)
  obtain ⟨W,hW,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hγNear
  obtain ⟨δ,hδ,hδW⟩ := Metric.mem_nhds_iff.mp hW
  let d := min δ B.duration
  have hd : 0<d := lt_min hδ B.duration_pos
  obtain ⟨s,hs,hsc⟩ := exists_lt_of_lt_csSup ⟨0,h0⟩ (show c-d < c by linarith)
  have hle : s≤c := le_csSup hB hs
  have hnear : γ s ∈ ball (γ c) B.radius := by
    apply hsub
    refine ⟨hδW ?_,hs.1⟩
    change dist s c < δ
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hle)]
    have hdd : d ≤ δ := min_le_left _ _
    linarith
  have hC : c ∈ S := by
    refine ⟨hc,append_endpoint hs.1.1 hle
      (hγ.mono (Icc_subset_Icc hs.1.1 hc.2)) hs.2 B hnear ?_⟩
    have hdd : d ≤ B.duration := min_le_right _ _
    linarith
  have hCT : c=T := by
    apply le_antisymm hc.2
    by_contra! h
    let t := c+min ((T-c)/2) (B.duration/2)
    have ht : c<t := by
      unfold t
      have hδ : 0 < min ((T-c)/2) (B.duration/2) := lt_min (by linarith) (by linarith [B.duration_pos])
      linarith
    have htt : t≤T := by
      have hδ : min ((T-c)/2) (B.duration/2) ≤ (T-c)/2 := min_le_left _ _
      unfold t
      linarith
    have he : t-c<B.duration := by
      have hδ : min ((T-c)/2) (B.duration/2) ≤ B.duration/2 := min_le_right _ _
      unfold t
      linarith [B.duration_pos]
    have hS : t ∈ S := ⟨⟨hc.1.trans ht.le,htt⟩,
      append_endpoint hc.1 ht.le (hγ.mono (Icc_subset_Icc hc.1 htt))
        hC.2 B (mem_ball_self B.radius_pos) he⟩
    exact (not_lt_of_ge (le_csSup hB hS)) ht
  rw [← hCT]
  exact hC.2

theorem finite_analytic_endpoint {γ : ℝ→PhaseState} {T : ℝ} (hT : 0≤T)
    (hγ : IsIntegralCurveOn γ (fun _ => parameterField) (Icc 0 T)) :
    AnalyticEndpoint (γ 0) (γ T) T := by
  obtain ⟨P,hP,h0,hA⟩ := finite_analytic_tracking hT hγ
  refine ⟨P,hP,h0,?_⟩
  filter_upwards [hA 1 (by norm_num)] with q h
  obtain ⟨η,hη,hη0,hη1,_⟩ := h
  exact ⟨η,hη,hη0,hη1⟩

#print axioms finite_arc_unique
#print axioms finite_analytic_endpoint
#print axioms finite_analytic_tracking

end

end VdPUnimodality
