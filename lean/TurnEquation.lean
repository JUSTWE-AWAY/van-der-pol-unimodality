import NormalizedTurn
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option Elab.async false

namespace VdPUnimodality

open Filter Set
open scoped ContDiff Topology

noncomputable section

def timeSlope (U : TurnInput → ℝ) (p : TurnInput) : ℝ :=
  fderiv ℝ U p (0,1)

theorem timeSlice_derivative {U : TurnInput → ℝ} {p : TurnInput}
    (hu : DifferentiableAt ℝ U p) :
    HasDerivAt (fun s => U (p.1,s)) (timeSlope U p) p.2 :=
  hu.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

theorem AnalyticTurn.local_equation {m a : ℝ} (C : AnalyticTurn m a) (ha : 0 < a) :
    ∀ᶠ p in 𝓝 ((m,a),0), 0 < C.speed p ∧
      HasDerivAt (fun s => C.speed (p.1,s)) (timeSlope C.speed p) p.2 ∧
      p.2*timeSlope C.speed p+C.speed p =
        2*(1-p.2^2)/C.speed p - 2*p.1.1*(p.1.2^2*(1-p.2^2)^2-1)*p.2 := by
  have hp : ∀ᶠ p : TurnInput in 𝓝 ((m,a),0), 0 < p.1.2 :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.eventually (eventually_gt_nhds ha)
  have hu0 : 0 < C.speed ((m,a),0) := by
    rw [C.speedOrigin]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hu : ∀ᶠ p in 𝓝 ((m,a),0), 0 < C.speed p :=
    C.speedSmooth.continuousAt.tendsto.eventually (eventually_gt_nhds hu0)
  have hT := C.timeSmooth.analyticAt.eventually_analyticAt
  have hU := C.speedSmooth.analyticAt.eventually_analyticAt
  have hchart := eventually_eventually_nhds.mpr C.coordinateIdentity
  filter_upwards [hp,hu,hT,hU,hchart,C.equation,C.zeroSpeed] with p hpa hpu ht hu' he hflow hz
  have ht' := timeSlice_derivative ht.differentiableAt
  have hU' := timeSlice_derivative hu'.differentiableAt
  refine ⟨hpu,hU',?_⟩
  by_cases htime : p.2 = 0
  · have hs := hz htime
    rw [htime,hs]
    norm_num
  let q := p.1
  let t := p.2
  let v := C.speed p
  let dt := timeSlope C.time p
  let dv := timeSlope C.speed p
  have hline : ContinuousAt (fun s : ℝ => (q,s)) t :=
    continuousAt_const.prodMk continuousAt_id
  have hID := hline.tendsto.eventually he
  have hcomp := hflow.scomp t ht'
  have hx := hasFDerivAt_fst.comp_hasDerivAt t hcomp
  have hv := hasFDerivAt_snd.comp_hasDerivAt t hcomp
  have hx0 := ((hasDerivAt_pow 2 t).const_sub 1).const_mul q.2
  have hv0 := (((hasDerivAt_id' t).const_mul (-q.2)).fun_mul hU')
  have hxEq : (fun s : ℝ => q.2*(1-s^2)) =ᶠ[𝓝 t]
      (fun s => (C.phase (q,C.time (q,s))).1) := by
    filter_upwards [hID] with s hs
    exact (congrArg Prod.fst hs).symm
  have hvEq : (fun s : ℝ => -q.2*s*C.speed (q,s)) =ᶠ[𝓝 t]
      (fun s => (C.phase (q,C.time (q,s))).2) := by
    filter_upwards [hID] with s hs
    exact (congrArg Prod.snd hs).symm
  have hx' := hx.unique (hx0.congr_of_eventuallyEq hxEq.symm)
  have hv' := hv.unique (hv0.congr_of_eventuallyEq hvEq.symm)
  have hpoint : C.phase (p.1,C.time p) = (p.1.2*(1-p.2^2),-p.1.2*p.2*C.speed p) :=
    mem_of_mem_nhds he
  change dt*(C.phase (q,C.time p)).2 = q.2 * -(2*t^(2-1)) at hx'
  rw [hpoint] at hx'
  have hv_alg : (dt*v-2)*(q.2*t)=0 := by
    change dt*(-q.2*t*v)=q.2 * -(2*t^(2-1)) at hx'
    norm_num at hx'
    linear_combination hx'
  have hr : dt = 2/v := (eq_div_iff hpu.ne').mpr
    (sub_eq_zero.mp ((mul_eq_zero.mp hv_alg).resolve_right (mul_ne_zero hpa.ne' htime)))
  change dt*(vdpField q.1 (C.phase (q,C.time p))).2 = (-q.2*1)*v + (-q.2*t)*dv at hv'
  rw [hpoint,hr] at hv'
  change (2/v)*(-(q.2*(1-t^2))-q.1*((q.2*(1-t^2))^2-1)*(-q.2*t*v)) =
    (-q.2*1)*v+(-q.2*t)*dv at hv'
  change t*dv+v = 2*(1-t^2)/v-2*q.1*(q.2^2*(1-t^2)^2-1)*t
  field_simp [show v ≠ 0 from hpu.ne'] at hv' ⊢
  have hprod : q.2 * (v*(t*dv+v)-(2*(1-t^2)-2*q.1*(q.2^2*(1-t^2)^2-1)*t*v))=0 := by
    linear_combination hv'
  have hcore := (mul_eq_zero.mp hprod).resolve_left hpa.ne'
  linear_combination hcore

#print axioms AnalyticTurn.local_equation

end

end VdPUnimodality
