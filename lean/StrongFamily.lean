import FamilyAssembly
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option Elab.async false

namespace VdPUnimodality.SmoothNormalizedFamily

open Set Filter
open scoped Topology ContDiff

noncomputable section

def spatialTime (a s : ℝ) : ℝ := Real.sqrt (s/a)

def spatialSpeed (N : SmoothNormalizedFamily) (a σ : ℝ) (p : Coordinates) : ℝ :=
  (a*Real.sqrt p.2)*(spatialTime a p.1*N.dampingSlice a σ (spatialTime a p.1,(Real.sqrt p.2)⁻¹))

private theorem spatialTime_mem {s a : ℝ} (ha : 0 < a) (hs : s ∈ Icc (0:ℝ) a) :
    spatialTime a s ∈ Icc (0:ℝ) 1 := by
  exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one).mpr ((div_le_one₀ ha).mpr hs.2)⟩

private theorem spatialTime_inside {s a : ℝ} (ha : 0 < a) (hs : s ∈ Ioo (0:ℝ) a) :
    spatialTime a s ∈ Ioo (0:ℝ) 1 := by
  refine ⟨Real.sqrt_pos.mpr (div_pos hs.1 ha),?_⟩
  simpa only [spatialTime,Real.sqrt_one] using
    Real.sqrt_lt_sqrt (div_nonneg hs.1.le ha.le) ((div_lt_one₀ ha).mpr hs.2)

private theorem spatialTime_hasDeriv {s a : ℝ} (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (spatialTime a) (1/(2*a*spatialTime a s)) s := by
  have hc := ((hasDerivAt_id' s).div_const a)
  have hd := (Real.hasDerivAt_sqrt (div_pos hs ha).ne').scomp s hc
  convert hd using 1
  · rfl
  · simp only [spatialTime,smul_eq_mul,div_eq_mul_inv,mul_inv_rev,one_mul]
    ring

private theorem spatial_smooth (N : SmoothNormalizedFamily) {s ε a σ : ℝ} (ha : Real.sqrt 3 < a)
    (hs : s ∈ Ioo (0:ℝ) a) (he : 0 < ε) :
    ContDiffAt ℝ ω (N.spatialSpeed a σ) (s,ε) := by
  have ha0 : 0 < a := (Real.sqrt_nonneg 3).trans_lt ha
  have ht : ContDiffAt ℝ ω (spatialTime a) s :=
    (Real.contDiffAt_sqrt (div_pos hs.1 ha0).ne').comp s (contDiffAt_id.div_const a)
  have he' : ContDiffAt ℝ ω Real.sqrt ε := Real.contDiffAt_sqrt he.ne'
  have ht' : ContDiffAt ℝ ω (fun p : Coordinates => spatialTime a p.1) (s,ε) :=
    ContDiffAt.comp (g:=spatialTime a) (f:=fun p : Coordinates => p.1) (s,ε) ht contDiffAt_fst
  have hc : ContDiffAt ℝ ω (fun p : Coordinates => Real.sqrt p.2) (s,ε) :=
    he'.comp (s,ε) contDiffAt_snd
  have hv : ContDiffAt ℝ ω (fun p : Coordinates => (Real.sqrt p.2)⁻¹) (s,ε) :=
    hc.inv (Real.sqrt_pos.mpr he).ne'
  have hu := N.dampingSlice_smooth (μ:=(Real.sqrt ε)⁻¹) (σ:=σ) ha
    (spatialTime_mem ha0 (Ioo_subset_Icc_self hs))
  have hu' : ContDiffAt ℝ ω (fun p : Coordinates =>
      N.dampingSlice a σ (spatialTime a p.1,(Real.sqrt p.2)⁻¹)) (s,ε) :=
    ContDiffAt.comp (g:=N.dampingSlice a σ)
      (f:=fun p : Coordinates => (spatialTime a p.1,(Real.sqrt p.2)⁻¹))
      (s,ε) hu (ht'.prodMk hv)
  exact (contDiffAt_const.mul hc).mul (ht'.mul hu')

theorem spatial_position_derivative (N : SmoothNormalizedFamily) {s ε a σ : ℝ}
    (ha : Real.sqrt 3 < a) (hs : s ∈ Ioo (0:ℝ) a) (he : 0 < ε) :
    HasDerivAt (fun x => N.spatialSpeed a σ (x,ε))
      (ε*(a-s)/N.spatialSpeed a σ (s,ε)+σ*((a-s)^2-1)) s := by
  have ha0 : 0 < a := (Real.sqrt_nonneg 3).trans_lt ha
  let t := spatialTime a s
  let c := Real.sqrt ε
  let U := N.dampingSlice a σ
  let k := c⁻¹
  let u := U (t,k)
  let dv := dtime U (t,k)
  have ht : t ∈ Ioo (0:ℝ) 1 := spatialTime_inside ha0 hs
  have htc := Ioo_subset_Icc_self ht
  have hc : 0 < c := Real.sqrt_pos.mpr he
  have hu : 0 < u := N.positive (-σ*k) a ha t htc
  have hu' : HasDerivAt (fun t => U (t,k)) dv t :=
    time_hasDerivAt ((N.dampingSlice_smooth (σ:=σ) (μ:=k) ha htc).differentiableAt (by simp))
  have hder := (hu'.unique (timeSlice_derivative
    ((N.smooth (-σ*k) a ha t htc).differentiableAt (by simp))))
  have hode := N.equation (-σ*k) a ha t htc
  rw [← hder] at hode
  have hval : u+t*dv = 2*(1-t^2)/u - 2*(-σ*k)*(a^2*(1-t^2)^2-1)*t := by
    change t*dv+u = _ at hode
    rwa [add_comm] at hode
  have hst : t^2=s/a := Real.sq_sqrt (div_nonneg hs.1.le ha0.le)
  have hx : a*(1-t^2)=a-s := by
    rw [hst]
    field_simp
  have hce : c^2=ε := Real.sq_sqrt he.le
  have h := (((hasDerivAt_id' t).fun_mul hu').const_mul (a*c)).scomp s
    (spatialTime_hasDeriv ha0 hs.1)
  convert h using 1
  · rfl
  · change ε*(a-s)/((a*c)*(t*u))+σ*((a-s)^2-1) = (1/(2*a*t))*((a*c)*(1*u+t*dv))
    rw [one_mul,hval,← hx,← hce]
    dsimp only [k]
    field_simp [ha0.ne',hc.ne',ht.1.ne',hu.ne']
    ring

def epsilonSensitivity (N : SmoothNormalizedFamily) (a σ ε s : ℝ) : ℝ :=
  let c := Real.sqrt ε
  let d := 1/(2*c)
  let y := (spatialTime a s,c⁻¹)
  let U := N.dampingSlice a σ
  a*(spatialTime a s)*(d*U y+c*(-d/c^2)*dparameter U y)

theorem spatial_epsilon_derivative (N : SmoothNormalizedFamily) {s ε a σ : ℝ}
    (ha : Real.sqrt 3 < a) (hs : s ∈ Icc (0:ℝ) a) (he : 0 < ε) :
    HasDerivAt (fun x => N.spatialSpeed a σ (s,x)) (N.epsilonSensitivity a σ ε s) ε := by
  let t := spatialTime a s
  let c := Real.sqrt ε
  let U := N.dampingSlice a σ
  have ht := spatialTime_mem ((Real.sqrt_nonneg 3).trans_lt ha) hs
  have hc : HasDerivAt Real.sqrt (1/(2*c)) ε := Real.hasDerivAt_sqrt he.ne'
  have hv := hc.inv (Real.sqrt_pos.mpr he).ne'
  have hu : HasDerivAt (fun m => U (t,m)) (dparameter U (t,c⁻¹)) c⁻¹ :=
    parameter_hasDerivAt ((N.dampingSlice_smooth (μ:=c⁻¹) (σ:=σ) ha ht).differentiableAt (by simp))
  have huv := HasDerivAt.scomp (h:=fun e : ℝ => (Real.sqrt e)⁻¹) ε hu hv
  have hh := (hc.fun_mul huv).const_mul (a*t)
  convert hh using 1
  · funext x
    change (a*Real.sqrt x)*(t*U (t,(Real.sqrt x)⁻¹)) =
      a*t*(Real.sqrt x*U (t,(Real.sqrt x)⁻¹))
    ring
  · simp only [epsilonSensitivity,smul_eq_mul,Function.comp_apply,c,t,U]
    ring

private theorem spatial_epsilon_partial (N : SmoothNormalizedFamily) {s ε a σ : ℝ}
    (ha : Real.sqrt 3 < a) (hs : s ∈ Ioo (0:ℝ) a) (he : 0 < ε) :
    dparameter (N.spatialSpeed a σ) (s,ε) = N.epsilonSensitivity a σ ε s :=
  (parameter_hasDerivAt ((spatial_smooth N ha hs he).differentiableAt (by simp))).unique
    (N.spatial_epsilon_derivative ha (Ioo_subset_Icc_self hs) he)

/-- The strong-end spatial variation follows from the normalized shoot and
commuting its mixed derivatives in positive position and epsilon. -/
theorem spatial_sensitivity_equation (N : SmoothNormalizedFamily) {s ε a σ : ℝ}
    (ha : Real.sqrt 3 < a) (hs : s ∈ Ioo (0:ℝ) a) (he : 0 < ε) :
    HasDerivAt (N.epsilonSensitivity a σ ε)
      ((a-s)/N.spatialSpeed a σ (s,ε) -
        ε*(a-s)*N.epsilonSensitivity a σ ε s/(N.spatialSpeed a σ (s,ε))^2) s := by
  let P := N.spatialSpeed a σ
  let F : Coordinates → ℝ := fun q => q.2*(a-q.1)/P q+σ*((a-q.1)^2-1)
  have ha0 := (Real.sqrt_nonneg 3).trans_lt ha
  have hst := spatialTime_inside ha0 hs
  have hPpos : 0 < P (s,ε) := by
    exact mul_pos (mul_pos ha0 (Real.sqrt_pos.mpr he)) (mul_pos hst.1
      (N.positive (-σ*(Real.sqrt ε)⁻¹) a ha (spatialTime a s) (Ioo_subset_Icc_self hst)))
  have hp (p : Coordinates) (hp : p ∈ Ioo (0:ℝ) a ×ˢ Ioi (0:ℝ)) :
      dtime P p = F p := by
    exact (time_hasDerivAt ((spatial_smooth N ha hp.1 hp.2).differentiableAt (by simp))).unique
      (N.spatial_position_derivative ha hp.1 hp.2)
  have hE : dtime P =ᶠ[𝓝 (s,ε)] F :=
    eventually_of_mem ((isOpen_Ioo.prod isOpen_Ioi).mem_nhds
      (show (s,ε) ∈ Ioo (0:ℝ) a ×ˢ Ioi (0:ℝ) from ⟨hs,he⟩)) hp
  have hS := spatial_smooth N (σ:=σ) ha hs he
  have hpE : HasDerivAt (fun e => P (s,e)) (dparameter P (s,ε)) ε :=
    parameter_hasDerivAt (hS.differentiableAt (by simp))
  have hF : HasDerivAt (fun e => F (s,e))
      ((a-s)/P (s,ε) - ε*(a-s)*dparameter P (s,ε)/(P (s,ε))^2) ε := by
    have h := (((hasDerivAt_id' ε).mul_const (a-s)).div hpE hPpos.ne').add_const (σ*((a-s)^2-1))
    convert h using 1
    simp only [one_mul]
    field_simp [hPpos.ne']
  have hel := time_of_parameter_partial (hS.of_le (by simp)) hE hF
  have hD := time_hasDerivAt
    ((dparameter_contDiffAt (n:=1) (hS.of_le (by simp))).differentiableAt one_ne_zero)
  rw [hel,N.spatial_epsilon_partial ha hs he] at hD
  apply hD.congr_of_eventuallyEq
  apply eventually_of_mem (Ioo_mem_nhds hs.1 hs.2)
  intro t ht
  exact (N.spatial_epsilon_partial ha ht he).symm

def spatialBranch (N : SmoothNormalizedFamily) {a ε σ : ℝ}
    (ha : Real.sqrt 3 < a) (he : 0 < ε) : VdpStrong.ShootingBranch ε a σ := by
  have ha0 := (Real.sqrt_nonneg 3).trans_lt ha
  have ht : Continuous (spatialTime a) := Real.continuous_sqrt.comp (continuous_id.div_const a)
  have hh (s : ℝ) (hs : s ∈ Icc (0:ℝ) a) :
      ContDiffAt ℝ ω (N.dampingSlice a σ) (spatialTime a s,(Real.sqrt ε)⁻¹) :=
    N.dampingSlice_smooth ha (spatialTime_mem ha0 hs)
  have hline (s : ℝ) :
      ContinuousAt (fun t => (spatialTime a t,(Real.sqrt ε)⁻¹)) s :=
    ht.continuousAt.prodMk continuousAt_const
  have hu : ContinuousOn (fun s => N.dampingSlice a σ (spatialTime a s,(Real.sqrt ε)⁻¹)) (Icc 0 a) := by
    intro s hs
    have h := ContinuousAt.comp (f:=fun t => (spatialTime a t,(Real.sqrt ε)⁻¹))
      (hh s hs).continuousAt (hline s)
    exact h.continuousWithinAt
  have hd : ContinuousOn (fun s => dparameter (N.dampingSlice a σ)
      (spatialTime a s,(Real.sqrt ε)⁻¹)) (Icc 0 a) := by
    intro s hs
    have hD := dparameter_contDiffAt (n:=1) ((hh s hs).of_le (by simp))
    have h := ContinuousAt.comp (f:=fun t => (spatialTime a t,(Real.sqrt ε)⁻¹))
      hD.continuousAt (hline s)
    exact h.continuousWithinAt
  refine ⟨(fun s => N.spatialSpeed a σ (s,ε)),N.epsilonSensitivity a σ ε,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [spatialSpeed,Pi.mul_apply] using
      (ht.continuousOn.mul hu).const_mul (a*Real.sqrt ε)
  · unfold epsilonSensitivity
    exact (ht.continuousOn.const_mul a).mul ((hu.const_mul _).add (hd.const_mul _))
  · simp [spatialSpeed,spatialTime]
  · simp [epsilonSensitivity,spatialTime]
  · intro s hs
    have hst := spatialTime_inside ha0 hs
    exact mul_pos (mul_pos ha0 (Real.sqrt_pos.mpr he)) (mul_pos hst.1
      (N.positive (-σ*(Real.sqrt ε)⁻¹) a ha (spatialTime a s) (Ioo_subset_Icc_self hst)))
  · exact fun s hs => N.spatial_position_derivative ha hs he
  · exact fun s hs => N.spatial_sensitivity_equation ha hs he

def spatialMismatch (N : SmoothNormalizedFamily) (a ε : ℝ) : ℝ :=
  N.spatialSpeed a 1 (a,ε)-N.spatialSpeed a (-1) (a,ε)

theorem spatial_mismatch_derivative (N : SmoothNormalizedFamily) {a ε : ℝ}
    (ha : Real.sqrt 3 < a) (he : 0 < ε) :
    HasDerivAt (N.spatialMismatch a) (N.epsilonSensitivity a 1 ε a-N.epsilonSensitivity a (-1) ε a) ε := by
  have hmem : a ∈ Icc (0:ℝ) a := ⟨(Real.sqrt_nonneg 3).trans ha.le,le_rfl⟩
  exact (N.spatial_epsilon_derivative (σ:=1) ha hmem he).fun_sub
    (N.spatial_epsilon_derivative (σ:= -1) ha hmem he)

theorem mismatch_scaling (N : SmoothNormalizedFamily) {a μ : ℝ} (ha : 0 < a) (hm : 0 < μ) :
    N.G (μ,a) = μ/a*N.spatialMismatch a ((μ^2)⁻¹) := by
  have ht : spatialTime a a=1 := by simp [spatialTime,ha.ne']
  have he : Real.sqrt ((μ^2)⁻¹) = μ⁻¹ := by rw [Real.sqrt_inv,Real.sqrt_sq hm.le]
  unfold spatialMismatch spatialSpeed
  simp only [ht,he,one_mul,inv_inv]
  unfold dampingSlice G
  simp only [neg_one_mul,neg_neg,one_mul]
  field_simp

theorem strong_identification (N : SmoothNormalizedFamily) {a μ : ℝ} (ha : Real.sqrt 3 < a)
    (hμ : 20 ≤ μ) (ha0 : 2 ≤ a) (ha1 : a < 81/40) : Nonempty (StrongIdentification N.G μ a) := by
  have hm : 0 < μ := by linarith
  let ε := (μ^2)⁻¹
  have he : 0 < ε := inv_pos.mpr (pow_pos hm 2)
  let α := Real.rpow ε (1/3:ℝ)
  have hα : 0 < α := Real.rpow_pos_of_pos he _
  have hαe : α^3=ε := by
    change (ε^(1/3:ℝ))^3=ε
    rw [← Real.rpow_natCast,← Real.rpow_mul he.le]
    norm_num
  have hrel : α^3*μ^2=1 := by rw [hαe]; exact inv_mul_cancel₀ (pow_ne_zero _ hm.ne')
  have H : 0 < α^3 := hαe.symm ▸ he
  refine ⟨⟨α,hα,hrel,ha0,ha1,N.spatialBranch ha H,N.spatialBranch ha H,
    N.spatialMismatch a,?_,?_⟩⟩
  · change HasDerivAt (N.spatialMismatch a)
        (N.epsilonSensitivity a 1 (α^3) a-N.epsilonSensitivity a (-1) (α^3) a) ε
    rw [hαe]
    exact N.spatial_mismatch_derivative ha he
  · filter_upwards [eventually_gt_nhds hm] with m hm'
    exact N.mismatch_scaling ((Real.sqrt_nonneg 3).trans_lt ha) hm'

#print axioms spatial_position_derivative
#print axioms spatial_sensitivity_equation
#print axioms strong_identification

end

end VdPUnimodality.SmoothNormalizedFamily
