import FamilyAssembly
import HarmonicShooting

set_option Elab.async false

namespace VdPUnimodality.SmoothNormalizedFamily

open Filter Set OdaniUnimodal.Replay UnimodalityWeak
open scoped ContDiff Topology

noncomputable section

def J (N : SmoothNormalizedFamily) : ℝ×ℝ→ℝ := paramPartial (paramPartial N.G)

def K (N : SmoothNormalizedFamily) : ℝ×ℝ→ℝ := paramPartial N.J

theorem g_parameter_deriv (N : SmoothNormalizedFamily) {a μ : ℝ} (ha : Real.sqrt 3 < a) :
    HasDerivAt (fun x => N.G (x,a)) (paramPartial N.G (μ,a)) μ :=
  time_hasDerivAt ((N.smooth_G (m:=μ) ha).differentiableAt (by simp))

theorem first_parameter_deriv (N : SmoothNormalizedFamily) {a μ : ℝ} (ha : Real.sqrt 3 < a) :
    HasDerivAt (fun x => paramPartial N.G (x,a)) (N.J (μ,a)) μ := by
  have h : ContDiffAt ℝ 1 (paramPartial N.G) (μ,a) :=
    ((N.smooth_G ha).fderiv_right (m:=1) (by simp)).clm_apply contDiffAt_const
  exact time_hasDerivAt (h.differentiableAt one_ne_zero)

theorem second_parameter_deriv (N : SmoothNormalizedFamily) {a μ : ℝ} (ha : Real.sqrt 3 < a) :
    HasDerivAt (fun x => N.J (x,a)) (N.K (μ,a)) μ := by
  have h : ContDiffAt ℝ 2 (paramPartial N.G) (μ,a) :=
    ((N.smooth_G ha).fderiv_right (m:=2) (by simp)).clm_apply contDiffAt_const
  have hJ : ContDiffAt ℝ 1 N.J (μ,a) :=
    (h.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  exact time_hasDerivAt (hJ.differentiableAt one_ne_zero)

theorem family_jet (N : SmoothNormalizedFamily) {a : ℝ} (ha : Real.sqrt 3 < a) :
    Jet3 mCert (fun m => N.G (m,a)) (fun m => paramPartial N.G (m,a))
      (fun m => N.J (m,a)) (fun m => N.K (m,a)) where
  cont0 _ _ := (N.g_parameter_deriv ha).continuousAt.continuousWithinAt
  cont1 _ _ := (N.first_parameter_deriv ha).continuousAt.continuousWithinAt
  cont2 _ _ := (N.second_parameter_deriv ha).continuousAt.continuousWithinAt
  deriv0 _ _ := N.g_parameter_deriv ha
  deriv1 _ _ := N.first_parameter_deriv ha
  deriv2 _ _ := N.second_parameter_deriv ha

theorem first_parameter_even (N : SmoothNormalizedFamily) {a : ℝ} (ha : Real.sqrt 3 < a)
    (m : ℝ) : paramPartial N.G (-m,a) = paramPartial N.G (m,a) := by
  have hneg : HasDerivAt (fun x => N.G (-x,a)) (-paramPartial N.G (-m,a)) m := by
    simpa only [Function.comp_def,id_eq,smul_eq_mul,neg_one_mul] using
      (N.g_parameter_deriv (μ:= -m) ha).scomp m (hasDerivAt_id m).neg
  have hf : (fun x => N.G (-x,a)) = (fun x => -N.G (x,a)) := by
    funext x
    simp [G,neg_sub]
  rw [hf] at hneg
  have hh := hneg.unique (N.g_parameter_deriv (μ:=m) ha).neg
  exact neg_injective hh

theorem second_parameter_zero (N : SmoothNormalizedFamily) {a : ℝ} (ha : Real.sqrt 3 < a) :
    N.J (0,a) = 0 := by
  have hneg : HasDerivAt (fun x => paramPartial N.G (-x,a)) (-N.J (0,a)) 0 := by
    simpa only [neg_zero,Function.comp_def,id_eq,smul_eq_mul,neg_one_mul] using
      (N.first_parameter_deriv (μ:= -(0:ℝ)) ha).scomp 0 (hasDerivAt_id (0:ℝ)).neg
  rw [show (fun x => paramPartial N.G (-x,a)) = fun x => paramPartial N.G (x,a) from
    funext (N.first_parameter_even ha)] at hneg
  have h := hneg.unique (N.first_parameter_deriv (μ:=0) ha)
  linarith

private theorem sqrt3_lt_two : Real.sqrt 3 < (2:ℝ) := by
  apply (sq_lt_sq₀ (Real.sqrt_nonneg 3) (by norm_num)).mp
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

theorem harmonic_initial_slope (N : SmoothNormalizedFamily) {a : ℝ} (ha : 2 ≤ a) :
    (a^2-4)/3 ≤ paramPartial N.G (0,a) ∧
      (a=2 → paramPartial N.G (0,a)=0) := by
  have ha' := sqrt3_lt_two.trans_le ha
  let U := N.dampingSlice a 1
  let p : ℝ→ℝ := fun t => dparameter U (t,0)
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ContDiffAt ℝ 3 (dparameter U) (t,0) :=
    dparameter_contDiffAt ((N.dampingSlice_smooth (μ:=0) (σ:=1) ha' ht).of_le (by simp))
  have hcont : ContinuousOn p (Icc 0 1) := by
    intro t ht
    have hl : ContinuousAt (fun s : ℝ => (s,(0:ℝ))) t := continuousAt_id.prodMk continuousAt_const
    have hc := ContinuousAt.comp (f:=fun s : ℝ => (s,(0:ℝ))) (hs t ht).continuousAt hl
    exact hc.continuousWithinAt
  have hode : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt p
      (-(1+2*(1-t^2)/(Real.sqrt (2-t^2))^2)/t*p t + 2*(a^2*(1-t^2)^2-1)) t := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hdd := time_hasDerivAt ((hs t ht').differentiableAt (by norm_num))
    have h2 : ContDiffAt ℝ 2 U (t,0) :=
      (N.dampingSlice_smooth (μ:=0) (σ:=1) ha' ht').of_le (by simp)
    have hev : dtime U =ᶠ[𝓝 (t,0)] (fun z => shootDrift z.1 (U z) + z.2*firstForcing (a^2) 1 z.1) :=
      eventually_of_mem ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (t,0) ∈ Ioo (0:ℝ) 1 ×ˢ (univ:Set ℝ) from ⟨ht,trivial⟩))
        (fun z hz => N.dampingSlice_equation ha' hz.1)
    have hup : U (t,0) ≠ 0 := by
      unfold U dampingSlice
      rw [mul_zero]
      exact (N.positive 0 a ha' t ht').ne'
    have hv : HasDerivAt (fun m => m*firstForcing (a^2) 1 t) (firstForcing (a^2) 1 t) 0 := by
      simpa only [one_mul] using (hasDerivAt_id' (0:ℝ)).mul_const (firstForcing (a^2) 1 t)
    have h := variationOfAdditiveForcing h2 ht.1.ne' hup hev hv
    have hh : U (t,0) = Real.sqrt (2-t^2) := by
      unfold U dampingSlice
      rw [mul_zero]
      exact harmonic_speed (N.orbitShoot 0 a ha') ht'
    rw [h,hh] at hdd
    simpa only [drift_u,firstForcing,one_mul] using hdd
  have hp := harmonic_sensitivity_at_section ha hcont hode
  have hparam : HasDerivAt (fun m : ℝ => U (1,m)) (p 1) 0 :=
    parameter_hasDerivAt
      ((N.dampingSlice_smooth (μ:=0) (σ:=1) ha' (t:=1) (by norm_num)).differentiableAt (by simp))
  have hpN : HasDerivAt (fun m => U (1,-m)) (-p 1) 0 := by
    have hp0 : HasDerivAt (fun m : ℝ => U (1,m)) (p 1) (-(0:ℝ)) := by rwa [neg_zero]
    simpa only [Function.comp_def,id_eq,smul_eq_mul,neg_one_mul] using
      HasDerivAt.scomp (h:=fun z : ℝ => -z) 0 hp0 (hasDerivAt_id' (0:ℝ)).neg
  have heq : (fun m => N.G (m,a)) = fun m => U (1,m)-U (1,-m) := by
    funext m
    simp [G,U,dampingSlice]
  have hG := N.g_parameter_deriv (μ:=0) ha'
  rw [heq] at hG
  have he : paramPartial N.G (0,a) = p 1 - -p 1 := hG.unique (hparam.fun_sub hpN)
  rw [he]
  exact ⟨by linarith [hp.1],fun h => by rw [hp.2 h]; ring⟩

/-- Real third-variation range supplied by a weak damping certificate. -/
def WeakThirdBound (N : SmoothNormalizedFamily) : Prop :=
  ∀ a ∈ Icc (2:ℝ) aUpper, ∀ m ∈ Ioo (0:ℝ) mCert,
    g3LowerCert ≤ N.K (m,a) ∧ N.K (m,a) ≤ g3UpperCert

theorem weak_brackets (N : SmoothNormalizedFamily) (hb : WeakThirdBound N)
    {m : ℝ} (hm : m ∈ Ioc (0:ℝ) (1/4)) :
    N.G (m,2)<0 ∧ 0<N.G (m,aUpper) := by
  have h2a : (2:ℝ) < aUpper := by norm_num [aUpper]
  have hx : m ∈ Ioc (0:ℝ) mCert := ⟨hm.1,hm.2.trans (by norm_num [mCert])⟩
  have hUa := sqrt3_lt_two.trans h2a
  have hGzero (a : ℝ) : N.G (0,a)=0 := by simp [G]
  constructor
  · exact lower_amplitude_bracket (f:=fun x => N.G (x,2)) (N.family_jet sqrt3_lt_two) (hGzero 2)
      ((N.harmonic_initial_slope (a:=2) le_rfl).2 rfl)
      (N.second_parameter_zero sqrt3_lt_two) weak_rational_acceptance.2.2.2.1
      (fun t ht => (hb 2 ⟨le_rfl,h2a.le⟩ t ht).2) hx
  · exact upper_amplitude_bracket (f:=fun x => N.G (x,aUpper)) (d:=(aUpper^2-4)/3)
      (N.family_jet hUa) (hGzero aUpper)
      (N.second_parameter_zero hUa) weak_rational_acceptance.2.2.1
      (N.harmonic_initial_slope h2a.le).1
      (by norm_num [aUpper,g3LowerCert,mCert])
      (fun t ht => (hb aUpper ⟨h2a.le,le_rfl⟩ t ht).1) hx

theorem weak_first_negative (N : SmoothNormalizedFamily) (hb : WeakThirdBound N)
    {m a : ℝ} (hm : m ∈ Ioc (0:ℝ) (1/4)) (ha : Real.sqrt 3 < a) (hroot : N.G (m,a)=0) :
    paramPartial N.G (m,a)<0 := by
  obtain ⟨hl,hr⟩ := N.weak_brackets hb hm
  have h2a : (2:ℝ) < aUpper := by norm_num [aUpper]
  have hU := sqrt3_lt_two.trans h2a
  have hbox : a ∈ Icc (2:ℝ) aUpper := by
    constructor
    · by_contra! h
      have hh : N.G (m,a) < N.G (m,2) := N.mismatch_strict hm.1 ha sqrt3_lt_two h
      rw [hroot] at hh
      exact (not_lt_of_ge hl.le) hh
    · by_contra! h
      have hh : N.G (m,aUpper) < N.G (m,a) := N.mismatch_strict hm.1 hU ha h
      rw [hroot] at hh
      exact (not_lt_of_ge hr.le) hh
  exact weak_cert_root_derivative_negative (N.family_jet ha) (by simp [G])
    (N.second_parameter_zero ha) (fun t ht => (hb a hbox t ht).2)
    ⟨hm.1,hm.2.trans (by norm_num [mCert])⟩ hroot

#print axioms harmonic_initial_slope
#print axioms weak_brackets
#print axioms weak_first_negative

end

end VdPUnimodality.SmoothNormalizedFamily
