import PhysicalIVP
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

set_option Elab.async false

namespace VdPUnimodality

open Filter Set Metric
open scoped Topology ContDiff

noncomputable section

private abbrev UnitInterval := Icc (0 : ℝ) 1
private abbrev ScalarPath := C(UnitInterval, ℝ)
private abbrev PhasePath := ScalarPath × ScalarPath
private abbrev FlowInput := (ℝ × (ℝ × ℝ)) × ℝ

private def unitExtend (f : ScalarPath) (x : ℝ) : ℝ :=
  f (projIcc 0 1 (by norm_num) x)

private theorem continuous_unitExtend (f : ScalarPath) : Continuous (unitExtend f) :=
  f.continuous.comp continuous_projIcc

private def primitiveValue (f : ScalarPath) (r : ℝ) : ℝ :=
  ∫ y in 0..r, unitExtend f y

private theorem primitiveValue_deriv (f : ScalarPath) (r : ℝ) :
    HasDerivAt (primitiveValue f) (unitExtend f r) r := by
  have hf := continuous_unitExtend f
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 r)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private def integratePathLinear : ScalarPath →ₗ[ℝ] ScalarPath where
  toFun f := ⟨fun r => primitiveValue f r, (continuous_iff_continuousAt.mpr
    (fun r => (primitiveValue_deriv f r).continuousAt)).comp continuous_subtypeVal⟩
  map_add' f g := by
    ext r
    change (∫ y in 0..(r:ℝ), unitExtend f y+unitExtend g y) = primitiveValue f r+primitiveValue g r
    exact intervalIntegral.integral_add ((continuous_unitExtend f).intervalIntegrable _ _)
      ((continuous_unitExtend g).intervalIntegrable _ _)
  map_smul' c f := by
    ext r
    change (∫ y in 0..(r:ℝ), c • unitExtend f y) = c • primitiveValue f r
    exact intervalIntegral.integral_smul c _

private def integratePath : ScalarPath →L[ℝ] ScalarPath :=
  integratePathLinear.mkContinuous 1 fun f => by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro r
    change ‖primitiveValue f r‖ ≤ 1*‖f‖
    have hf : ‖primitiveValue f r‖ ≤ ‖f‖*|(r:ℝ)-0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun y _ =>
        ContinuousMap.norm_coe_le_norm f _
    rw [sub_zero, abs_of_nonneg r.property.1] at hf
    exact hf.trans (by simpa only [one_mul, mul_one] using
      mul_le_mul_of_nonneg_left r.property.2 (norm_nonneg f))

private def constPath (x : ℝ) : ScalarPath := x • 1

private def basePath (p : FlowInput) : PhasePath :=
  (constPath p.1.2.1, constPath p.1.2.2)

private def liftedAcceleration (m : ℝ) (y : PhasePath) : ScalarPath :=
  -y.1 - m • ((y.1^2-1)*y.2)

private def integralEquation (p : FlowInput × PhasePath) : PhasePath :=
  p.2-basePath p.1-p.1.2 •
    (integratePath p.2.2, integratePath (liftedAcceleration p.1.1.1 p.2))

private theorem integralEquation_smooth : ContDiff ℝ ω integralEquation := by
  unfold integralEquation basePath constPath liftedAcceleration
  fun_prop

private theorem integralEquation_zero_time (q : ℝ × (ℝ × ℝ)) (y : PhasePath) :
    integralEquation ((q,0),y) = y-basePath (q,0) := by
  simp [integralEquation]

private theorem smooth_trace_at_departure {q₀ : ℝ × (ℝ × ℝ)} {r e : ℝ}
    {F : FlowInput → ℝ × (ℝ × ℝ)}
    (hr : 0 < r) (he : 0 < e)
    (hc : ContinuousOn F (closedBall q₀ r ×ˢ Icc (-e) e))
    (h0 : ∀ q ∈ closedBall q₀ r, F (q,0) = q)
    (hm : ∀ q ∈ closedBall q₀ r, ∀ t ∈ Icc (-e) e, (F (q,t)).1 = q.1)
    (hd : ∀ q ∈ closedBall q₀ r, ∀ t ∈ Ioo (-e) e,
      HasDerivAt (fun s => (F (q,s)).2) (vdpField q.1 (F (q,t)).2) t) :
    ∃ Y : FlowInput → PhasePath, ContDiffAt ℝ ω Y (q₀,0) ∧
      Y (q₀,0) = basePath (q₀,0) ∧
      ∀ᶠ p in 𝓝 (q₀,0), integralEquation (p,Y p)=0 ∧
        ∀ t : UnitInterval, (p.1.1,(Y p).1 t,(Y p).2 t) = F (p.1,p.2*t) := by
  classical
  let p₀ : FlowInput := (q₀,0)
  let y₀ := basePath p₀
  let domain := ball q₀ r ×ˢ Ioo (-e) e
  have hdom : domain ∈ 𝓝 p₀ :=
    (isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨mem_ball_self hr, by
      change -e < 0 ∧ (0:ℝ) < e
      exact ⟨by linarith, he⟩⟩
  have hp0 (p : FlowInput) (hp : p ∈ domain) :
      p.1 ∈ closedBall q₀ r := ball_subset_closedBall hp.1
  have htime (p : FlowInput) (hp : p ∈ domain) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      p.2*t ∈ Ioo (-e) e := by
    have hmid : -e < p.2 ∧ p.2 < e := hp.2
    have habs : |p.2*t| < e := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg p.2)).trans_lt
        (by simpa only [mul_one] using abs_lt.mpr hmid)
    exact abs_lt.mp habs
  have hcont (p : FlowInput) (hp : p ∈ domain) :
      ContinuousOn (fun t : ℝ => (F (p.1,p.2*t)).2) (Icc 0 1) :=
    continuous_snd.comp_continuousOn (hc.comp
      (continuous_const.prodMk (continuous_const.mul continuous_id)).continuousOn
      (fun t ht => ⟨hp0 p hp,Ioo_subset_Icc_self (htime p hp t ht)⟩))
  let trace (p : FlowInput) : PhasePath :=
    if hp : p ∈ domain then
      (⟨fun t => (F (p.1,p.2*t)).2.1,
          (continuousOn_iff_continuous_domRestrict.mp (continuous_fst.comp_continuousOn (hcont p hp)))⟩,
        ⟨fun t => (F (p.1,p.2*t)).2.2,
          (continuousOn_iff_continuous_domRestrict.mp (continuous_snd.comp_continuousOn (hcont p hp)))⟩)
    else y₀
  have htrace (p : FlowInput) (hp : p ∈ domain) (t : UnitInterval) :
    ((trace p).1 t, (trace p).2 t) = (F (p.1,p.2*t)).2 := by
    simp only [trace, dite_eq_left hp]
    rfl
  have hy0 : integralEquation (p₀,y₀) = 0 := by simp [p₀, y₀, integralEquation_zero_time]
  have heqn (p : FlowInput) (hp : p ∈ domain) : integralEquation (p,trace p) = 0 := by
    let g : ℝ → ℝ × ℝ := fun t => (F (p.1,p.2*t)).2
    have hstart : g 0 = p.1.2 := by simp [g, h0 p.1 (hp0 p hp)]
    have hder (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        HasDerivAt g (p.2 • vdpField p.1.1 (g t)) t := by
      simpa only [g, mul_one, Function.comp_def, id_eq] using
        (hd p.1 (hp0 p hp) (p.2*t) (htime p hp t ht)).scomp t
          ((hasDerivAt_id t).const_mul p.2)
    let v := (trace p).2
    let a := liftedAcceleration p.1.1 (trace p)
    have hV (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : unitExtend v t = (g t).2 := by
      have h := congrArg Prod.snd (htrace p hp ⟨t,ht⟩)
      simpa only [unitExtend, v, g, projIcc_of_mem (by norm_num : (0:ℝ) ≤ 1) ht] using h
    have hA (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        unitExtend a t = (vdpField p.1.1 (g t)).2 := by
      have h := htrace p hp ⟨t,ht⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      change (trace p).1 ⟨t,ht⟩ = (g t).1 at h1
      change (trace p).2 ⟨t,ht⟩ = (g t).2 at h2
      simp [a, unitExtend, liftedAcceleration, vdpField, projIcc_of_mem (by norm_num : (0:ℝ) ≤ 1) ht]
      rw [h1, h2, mul_assoc]
    have hend (t : UnitInterval) := htrace p hp t
    apply Prod.ext
    · ext t
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
        (continuous_fst.comp_continuousOn ((hcont p hp).mono
          (fun _ hs => ⟨hs.1,hs.2.trans t.property.2⟩)))
        (fun s hs => by
          have h := hasFDerivAt_fst.comp_hasDerivAt s
            (hder s ⟨hs.1.le,hs.2.le.trans t.property.2⟩)
          simpa [vdpField, hV s ⟨hs.1.le,hs.2.le.trans t.property.2⟩] using h)
        (((continuous_unitExtend v).const_mul p.2).intervalIntegrable 0 t)
      rw [intervalIntegral.integral_const_mul] at hi
      change p.2 * (∫ x in 0..(t:ℝ), unitExtend v x) = (g t).1 - (g 0).1 at hi
      rw [hstart] at hi
      have hl := congrArg Prod.fst (hend t)
      simp only [integralEquation, basePath, constPath, Prod.fst_sub, Prod.smul_fst,
        ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul,
        mul_one]
      change (trace p).1 t-p.1.2.1-p.2*primitiveValue v t = 0
      unfold primitiveValue
      linarith
    · ext t
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
        (continuous_snd.comp_continuousOn ((hcont p hp).mono
          (fun _ hs => ⟨hs.1,hs.2.trans t.property.2⟩)))
        (fun s hs => by
          have h := hasFDerivAt_snd.comp_hasDerivAt s
            (hder s ⟨hs.1.le,hs.2.le.trans t.property.2⟩)
          simpa [hA s ⟨hs.1.le,hs.2.le.trans t.property.2⟩] using h)
        (((continuous_unitExtend a).const_mul p.2).intervalIntegrable 0 t)
      rw [intervalIntegral.integral_const_mul] at hi
      change p.2 * (∫ x in 0..(t:ℝ), unitExtend a x) = (g t).2 - (g 0).2 at hi
      rw [hstart] at hi
      have hl := congrArg Prod.snd (hend t)
      simp only [integralEquation, basePath, constPath, Prod.snd_sub, Prod.smul_snd,
        ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul,
        mul_one]
      change (trace p).2 t-p.1.2.2-p.2*primitiveValue a t = 0
      unfold primitiveValue
      linarith
  have hT : Tendsto trace (𝓝 p₀) (𝓝 y₀) := by
    have hp₀ : p₀ ∈ closedBall q₀ r ×ˢ Icc (-e) e :=
      ⟨mem_closedBall_self hr.le,by constructor <;> linarith⟩
    have hf0 : F p₀ = q₀ := h0 q₀ hp₀.1
    have hC : ContinuousAt F p₀ := (hc p₀ hp₀).continuousAt
      (Filter.mem_of_superset hdom (fun p hp => ⟨hp0 p hp,Ioo_subset_Icc_self hp.2⟩))
    rw [Metric.tendsto_nhds] at *
    intro ε hε
    have hhop := (Metric.tendsto_nhds.mp hC.tendsto) (ε/2) (by positivity)
    obtain ⟨δ,hδ,hclose⟩ := Metric.eventually_nhds_iff.mp hhop
    filter_upwards [hdom, Metric.ball_mem_nhds p₀ hδ] with p hp hb
    have hdb : dist p p₀ < δ := hb
    have hnear (t : UnitInterval) : dist (p.1,p.2*(t:ℝ)) p₀ < δ := by
      rw [Prod.dist_eq, max_lt_iff] at hdb ⊢
      refine ⟨hdb.1, ?_⟩
      have hab : |p.2*(t:ℝ)| ≤ |p.2| := by
        rw [abs_mul, abs_of_nonneg t.property.1]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left t.property.2 (abs_nonneg p.2)
      change dist (p.2*(t:ℝ)) 0 < δ
      simpa only [dist_zero_right, Real.norm_eq_abs] using
        hab.trans_lt (by simpa [p₀, Real.dist_eq] using hdb.2)
    have hx (t : UnitInterval) := hclose (show (p.1,p.2*(t:ℝ)) ∈ ball p₀ δ from hnear t)
    have hxy (t : UnitInterval) : ‖(trace p).1 t-q₀.2.1‖ < ε/2 ∧ ‖(trace p).2 t-q₀.2.2‖ < ε/2 := by
      have h := hx t
      rw [hf0, Prod.dist_eq, max_lt_iff] at h
      have hh := h.2
      rw [Prod.dist_eq, max_lt_iff] at hh
      have hl := htrace p hp t
      simpa only [← dist_eq_norm, ← hl] using hh
    rw [dist_eq_norm, Prod.norm_def, max_lt_iff]
    constructor
    · apply lt_of_le_of_lt _ (show ε/2 < ε by linarith)
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      simpa [y₀, basePath, constPath, p₀] using (hxy t).1.le
    · apply lt_of_le_of_lt _ (show ε/2 < ε by linarith)
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      simpa [y₀, basePath, constPath, p₀] using (hxy t).2.le
  have hI := integralEquation_smooth.contDiffAt (x := (p₀,y₀))
  have hne : (ω : ℕ∞ω) ≠ 0 := by simp
  have hid : (fderiv ℝ integralEquation (p₀,y₀) ∘L
        ContinuousLinearMap.inr ℝ FlowInput PhasePath) = ContinuousLinearMap.id ℝ PhasePath := by
    have hline : HasFDerivAt (fun y : PhasePath => (p₀,y))
        (ContinuousLinearMap.inr ℝ FlowInput PhasePath) y₀ := by
      have hlin : HasFDerivAt (ContinuousLinearMap.inr ℝ FlowInput PhasePath)
          (ContinuousLinearMap.inr ℝ FlowInput PhasePath) y₀ :=
        ContinuousLinearMap.hasFDerivAt _
      simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
        hlin.const_add (p₀, (0:PhasePath))
    have hi := (hI.differentiableAt hne).hasFDerivAt.comp y₀ hline
    have hv : HasFDerivAt (fun y : PhasePath => integralEquation (p₀,y))
        (ContinuousLinearMap.id ℝ PhasePath) y₀ := by
      have hEq : (fun y : PhasePath => integralEquation (p₀,y)) = (fun y => y-y₀) :=
        funext (integralEquation_zero_time q₀)
      rw [hEq]
      exact (hasFDerivAt_id y₀).sub_const y₀
    exact hi.unique hv
  have hinv : (fderiv ℝ integralEquation (p₀,y₀) ∘L
        ContinuousLinearMap.inr ℝ FlowInput PhasePath).IsInvertible := by
    rw [hid]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ PhasePath)
  let solution := hI.implicitFunction hne hinv
  have hcs : ContDiffAt ℝ ω solution p₀ := hI.contDiffAt_implicitFunction hne hinv
  have hrep := (tendsto_id.prodMk_nhds hT).eventually
    (hI.eventually_apply_eq_iff_implicitFunction hne hinv)
  have hh : solution =ᶠ[𝓝 p₀] trace := by
    filter_upwards [hrep,hdom] with p h hp
    exact h.mp ((heqn p hp).trans hy0.symm)
  refine ⟨solution,hcs,hI.implicitFunction_apply_self hne hinv,?_⟩
  filter_upwards [hh,hdom] with p hp hd
  rw [hp]
  refine ⟨heqn p hd,?_⟩
  intro t
  exact Prod.ext (hm p.1 (hp0 p hd) (p.2*t) (Ioo_subset_Icc_self (htime p hd t t.property))).symm
    (htrace p hd t)

/-- Endpoint values of any continuous local van der Pol flow are jointly
analytic at zero travel time. The parameter-dependent time is scaled to
the fixed interval [0,1] before applying the Banach implicit theorem. -/
theorem smooth_at_departure {q₀ : ℝ × (ℝ × ℝ)} {r e : ℝ}
    {F : FlowInput → ℝ × (ℝ × ℝ)}
    (hr : 0 < r) (he : 0 < e)
    (hc : ContinuousOn F (closedBall q₀ r ×ˢ Icc (-e) e))
    (h0 : ∀ q ∈ closedBall q₀ r, F (q,0) = q)
    (hm : ∀ q ∈ closedBall q₀ r, ∀ t ∈ Icc (-e) e, (F (q,t)).1 = q.1)
    (hd : ∀ q ∈ closedBall q₀ r, ∀ t ∈ Ioo (-e) e,
      HasDerivAt (fun s => (F (q,s)).2) (vdpField q.1 (F (q,t)).2) t) :
    ContDiffAt ℝ ω F (q₀,0) := by
  obtain ⟨solution,hcs,_,hh⟩ := smooth_trace_at_departure hr he hc h0 hm hd
  let one : UnitInterval := ⟨1,by norm_num⟩
  have hxy : ContDiffAt ℝ ω (fun p => ((solution p).1 one,(solution p).2 one)) (q₀,0) :=
    ((ContinuousMap.evalCLM ℝ (M := ℝ) one).contDiff.contDiffAt.comp (q₀,0) hcs.fst).prodMk
      ((ContinuousMap.evalCLM ℝ (M := ℝ) one).contDiff.contDiffAt.comp (q₀,0) hcs.snd)
  have hz := (contDiffAt_fst.fst.prodMk hxy :
    ContDiffAt ℝ ω (fun p : FlowInput => (p.1.1,(solution p).1 one,(solution p).2 one)) (q₀,0))
  apply hz.congr_of_eventuallyEq
  filter_upwards [hh] with p hp
  simpa only [one,mul_one] using (hp.2 one).symm

private theorem integrate_const (c : ℝ) (t : UnitInterval) :
    integratePath (constPath c) t = c*t := by
  change primitiveValue (constPath c) t = _
  simp [primitiveValue, unitExtend, constPath, mul_comm]

private theorem integrate_twice_const (c : ℝ) (t : UnitInterval) :
    integratePath (integratePath (constPath c)) t = c*(t:ℝ)^2/2 := by
  change primitiveValue (integratePath (constPath c)) t = _
  unfold primitiveValue
  have hI : (∫ y in 0..(t:ℝ), unitExtend (integratePath (constPath c)) y) =
      ∫ y in 0..(t:ℝ), c*y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le t.property.1] at hy
    have hmem : y ∈ Icc (0:ℝ) 1 := ⟨hy.1,hy.2.trans t.property.2⟩
    simpa only [unitExtend,projIcc_of_mem (by norm_num : (0:ℝ) ≤ 1) hmem] using
      integrate_const c ⟨y,hmem⟩
  rw [hI,intervalIntegral.integral_const_mul,integral_id]
  ring

/-- The damping and position at the turn, paired with physical time. -/
abbrev TurnInput := (ℝ × ℝ) × ℝ

def turnInput (p : TurnInput) : FlowInput := ((p.1.1,p.1.2,0),p.2)

private theorem lifted_on_turn (p : TurnInput) :
    liftedAcceleration p.1.1 (basePath (turnInput p)) = constPath (-p.1.2) := by
  ext t
  simp [basePath,constPath,liftedAcceleration,turnInput]

/-- Division by physical time (once for velocity, twice for position) at
the initial turn. The quotient functions are analytic without dividing by
physical time in their construction. -/
theorem analytic_turn_factors {m a r e : ℝ}
    {F : FlowInput → ℝ × (ℝ × ℝ)}
    (hr : 0 < r) (he : 0 < e)
    (hc : ContinuousOn F (closedBall (m,a,0) r ×ˢ Icc (-e) e))
    (h0 : ∀ q ∈ closedBall (m,a,0) r, F (q,0) = q)
    (hm : ∀ q ∈ closedBall (m,a,0) r, ∀ τ ∈ Icc (-e) e, (F (q,τ)).1 = q.1)
    (hd : ∀ q ∈ closedBall (m,a,0) r, ∀ τ ∈ Ioo (-e) e,
      HasDerivAt (fun s => (F (q,s)).2) (vdpField q.1 (F (q,τ)).2) τ) :
    ∃ R K : TurnInput → ℝ, ContDiffAt ℝ ω R ((m,a),0) ∧
      ContDiffAt ℝ ω K ((m,a),0) ∧ R ((m,a),0)=a/2 ∧ K ((m,a),0)=a ∧
      ∀ᶠ p in 𝓝 ((m,a),0),
        (F (turnInput p)).2 = (p.1.2-p.2^2*R p,-(p.2*K p)) ∧
          (p.2=0 → R p=p.1.2/2 ∧ K p=p.1.2) := by
  obtain ⟨Y,hy,hy0,hY⟩ := smooth_trace_at_departure hr he hc h0 hm hd
  let one : UnitInterval := ⟨1,by norm_num⟩
  let z₀ : TurnInput := ((m,a),0)
  let acc : TurnInput → ScalarPath := fun p => liftedAcceleration p.1.1 (Y (turnInput p))
  let K : TurnInput → ℝ := fun p => -(integratePath (acc p) one)
  let R : TurnInput → ℝ := fun p => -(integratePath (integratePath (acc p)) one)
  have hz : ContDiffAt ℝ ω turnInput z₀ := by unfold turnInput; fun_prop
  have hs : ContDiffAt ℝ ω (fun p => Y (turnInput p)) z₀ := hy.comp z₀ hz
  have hA : ContDiffAt ℝ ω acc z₀ := by
    unfold acc liftedAcceleration
    fun_prop
  have hi {H : TurnInput → ScalarPath} (h : ContDiffAt ℝ ω H z₀) :
      ContDiffAt ℝ ω (fun p => integratePath (H p)) z₀ :=
    integratePath.contDiff.contDiffAt.comp z₀ h
  have hv {H : TurnInput → ScalarPath} (h : ContDiffAt ℝ ω H z₀) :
      ContDiffAt ℝ ω (fun p => H p one) z₀ :=
    (ContinuousMap.evalCLM ℝ (M := ℝ) one).contDiff.contDiffAt.comp z₀ h
  have ha0 : acc z₀ = constPath (-a) := by
    change liftedAcceleration m (Y ((m,a,0),0)) = _
    rw [hy0]
    exact lifted_on_turn z₀
  refine ⟨R,K,(hv (hi (hi hA))).neg,(hv (hi hA)).neg,?_,?_,?_⟩
  · change -(integratePath (integratePath (acc z₀)) one) = a/2
    rw [ha0,integrate_twice_const]
    simp [one,neg_div]
  · change -(integratePath (acc z₀) one) = a
    rw [ha0, integrate_const]
    simp [one]
  · have hY' := hz.continuousAt.tendsto.eventually hY
    filter_upwards [hY'] with p hp
    have hacc := hp.1
    change integralEquation (turnInput p,Y (turnInput p))=0 at hacc
    constructor
    · have hpoint := hp.2 one
      simp only [one,mul_one] at hpoint
      change (p.1.1,(Y (turnInput p)).1 one,(Y (turnInput p)).2 one) = F (turnInput p) at hpoint
      rw [← hpoint]
      have hvel : (Y (turnInput p)).2 = p.2 • integratePath (acc p) := by
        have h := congrArg Prod.snd hacc
        simpa [integralEquation,basePath,constPath,turnInput,acc,sub_eq_zero] using h
      have hpos : (Y (turnInput p)).1 =
          constPath p.1.2+p.2 • integratePath ((Y (turnInput p)).2) := by
        have h := congrArg Prod.fst hacc
        simp only [integralEquation,basePath,turnInput,Prod.fst_sub,Prod.smul_fst] at h
        rw [Prod.fst_zero,sub_eq_zero,sub_eq_iff_eq_add,add_comm] at h
        exact h
      rw [hpos,hvel,ContinuousLinearMap.map_smul]
      apply Prod.ext
      · simp [R,constPath]
        ring
      · simp [K]
    · intro ht
      have g : integralEquation (turnInput p,Y (turnInput p)) =
          Y (turnInput p)-basePath (turnInput p) := by
        simp [integralEquation,turnInput,ht]
      have hy' := sub_eq_zero.mp (g.symm.trans hacc)
      have ha' : acc p = constPath (-p.1.2) := by
        unfold acc
        rw [hy',lifted_on_turn]
      constructor
      · simp [R,ha',integrate_twice_const,one,neg_div]
      · simp [K,ha',integrate_const,one]

#print axioms smooth_at_departure
#print axioms analytic_turn_factors

end

end VdPUnimodality
