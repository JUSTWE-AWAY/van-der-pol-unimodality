module

public import StrongPlusSpeed
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

@[expose] public section

open Set

namespace VdpStrong

noncomputable def cutoff (eps : ℝ) : ℝ := 4*eps/9

theorem cutoff_pos {eps : ℝ} (he : 0<eps) : 0<cutoff eps := by
  unfold cutoff
  positivity

theorem cutoff_lt_A1 {eps A : ℝ} (he : eps≤1/400) (hA : 2≤A) :
    cutoff eps<A-1 := by
  unfold cutoff
  linarith

/-- Near a zero-speed departure, the squared-speed estimate gives
p(s)≥1.99√ε√s for the entire interval of the first comparison. -/
theorem plus_near_speed {eps A s : ℝ} (he : 0<eps) (he400 : eps≤1/400)
    (hA : 2≤A) (S : ShootingBranch eps A 1)
    (hs : s ∈ Ioo (0:ℝ) (cutoff eps)) :
    (199:ℝ)/100*Real.sqrt eps*Real.sqrt s≤S.p s := by
  have hcut := cutoff_lt_A1 he400 hA
  have hsA : s ∈ Ioo (0:ℝ) A := ⟨hs.1,by linarith [hs.2]⟩
  have hp := S.p_pos s hsA
  have hsq := plus_speed_square hA S s ⟨hs.1.le,hs.2.le.trans hcut.le⟩
  have hterm : ((199:ℝ)/100)^2≤2*A-s := by
    have hh : s<cutoff eps := hs.2
    unfold cutoff at hh
    linarith
  have hmul := mul_le_mul_of_nonneg_left hterm (mul_nonneg he.le hs.1.le)
  rw [show eps*(A^2-(A-s)^2)=eps*s*(2*A-s) by ring] at hsq
  have heq : ((199:ℝ)/100*Real.sqrt eps*Real.sqrt s)^2 =
      eps*s*((199:ℝ)/100)^2 := by
    calc
      _ = ((199:ℝ)/100)^2*(Real.sqrt eps)^2*(Real.sqrt s)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt he.le,Real.sq_sqrt hs.1.le]; ring
  apply (sq_le_sq₀ (by positivity) hp.le).1
  rw [heq]
  exact hmul.trans hsq

/-- The initial singular interval is bounded by a square-root
comparison from its zero endpoint. -/
theorem plus_near_gain {eps A : ℝ} (he : 0<eps) (he400 : eps≤1/400)
    (hA : 2≤A) (hAup : A≤81/40) (S : ShootingBranch eps A 1) :
    S.z (cutoff eps)≤(270:ℝ)/199 := by
  let C : ℝ := (81/40:ℝ)/((199/100:ℝ)*Real.sqrt eps)
  let W : ℝ → ℝ := fun s => S.z s-2*C*Real.sqrt s
  have hCut := cutoff_lt_A1 he400 hA
  have hcutp := cutoff_pos he
  have hsub : Icc (0:ℝ) (cutoff eps) ⊆ Icc 0 A :=
    Icc_subset_Icc le_rfl (by linarith)
  have hg : Continuous (fun s : ℝ => 2*C*Real.sqrt s) := by fun_prop
  have hWc : ContinuousOn W (Icc 0 (cutoff eps)) :=
    (S.z_cont.mono hsub).sub hg.continuousOn
  have hWa : AntitoneOn W (Icc 0 (cutoff eps)) := by
    apply anti_from_derivative hWc
    intro s hs
    have hsA : s ∈ Ioo (0:ℝ) A := ⟨hs.1,by linarith [hs.2]⟩
    have hp := S.p_pos s hsA
    have hPlo := plus_near_speed he he400 hA S hs
    have hss : 0<Real.sqrt s := Real.sqrt_pos.2 hs.1
    have hden : 0<(199:ℝ)/100*Real.sqrt eps*Real.sqrt s := by positivity
    have hx : 0≤A-s := sub_nonneg.mpr hsA.2.le
    have hr1 : (A-s)/S.p s≤(81:ℝ)/40/S.p s :=
      div_le_div_of_nonneg_right (by linarith [hs.1]) hp.le
    have hr2 : (81:ℝ)/40/S.p s≤
        (81:ℝ)/40/((199:ℝ)/100*Real.sqrt eps*Real.sqrt s) :=
      div_le_div_of_nonneg_left (by norm_num) hden hPlo
    have hreq : (81:ℝ)/40/((199:ℝ)/100*Real.sqrt eps*Real.sqrt s)=
        C/Real.sqrt s := by
      unfold C
      field_simp [(Real.sqrt_pos.2 he).ne', hss.ne']
    have hzup := branch_zder_upper he.le (by linarith : 0≤A) S s hsA
    have hdu : HasDerivAt (fun t : ℝ => 2*C*Real.sqrt t)
        (C/Real.sqrt s) s := by
      convert (Real.hasDerivAt_sqrt hs.1.ne').const_mul (2*C) using 1
      field_simp [hss.ne']
    have hd : HasDerivAt W
        ((A-s)/S.p s-eps*(A-s)*S.z s/(S.p s)^2-C/Real.sqrt s) s :=
      (S.z_ode s hsA).sub hdu
    have hfin : (A-s)/S.p s≤C/Real.sqrt s := (hr1.trans hr2).trans_eq hreq
    exact ⟨_,by linarith,hd⟩
  have h0 : W 0=0 := by unfold W; rw [S.z_zero,Real.sqrt_zero,mul_zero,sub_zero]
  have hh := hWa ⟨le_rfl,hcutp.le⟩ ⟨hcutp.le,le_rfl⟩ hcutp.le
  rw [h0] at hh
  have hz : S.z (cutoff eps)≤2*C*Real.sqrt (cutoff eps) := sub_nonpos.mp hh
  have hsqrt : Real.sqrt (cutoff eps)=(2:ℝ)/3*Real.sqrt eps := by
    rw [show cutoff eps=((2:ℝ)/3)^2*eps by unfold cutoff; ring,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hz
  have heq : 2*C*((2:ℝ)/3*Real.sqrt eps)=(270:ℝ)/199 := by
    unfold C
    field_simp [(Real.sqrt_pos.2 he).ne']
    ring
  exact hz.trans_eq heq

noncomputable def farPrimitive (s : ℝ) : ℝ := (2/3:ℝ)*Real.log s+s/4

theorem deriv_farPrimitive {s : ℝ} (hs : 0<s) :
    HasDerivAt farPrimitive (2/(3*s)+1/4) s := by
  unfold farPrimitive
  have hl := (Real.hasDerivAt_log hs.ne').const_mul (2/3:ℝ)
  have hlin := (hasDerivAt_id s).div_const (4:ℝ)
  convert hl.add hlin using 1
  · rfl
  · field_simp [hs.ne']

/-- The second, nonsingular comparison uses the logarithmic primitive. -/
theorem plus_far_gain {eps A : ℝ} (he : 0<eps) (he400 : eps≤1/400)
    (hA : 2≤A) (S : ShootingBranch eps A 1) :
    S.z (A-1)≤S.z (cutoff eps)+
      (2/3:ℝ)*(Real.log (A-1)-Real.log (cutoff eps))+(A-1-cutoff eps)/4 := by
  let W : ℝ → ℝ := fun s => S.z s-farPrimitive s
  have hcutp := cutoff_pos he
  have hcut := cutoff_lt_A1 he400 hA
  have hsub : Icc (cutoff eps) (A-1) ⊆ Icc 0 A :=
    Icc_subset_Icc hcutp.le (by linarith)
  have hg : ContinuousOn farPrimitive (Icc (cutoff eps) (A-1)) := by
    intro s hs
    exact (deriv_farPrimitive (hcutp.trans_le hs.1)).continuousAt.continuousWithinAt
  have hWc : ContinuousOn W (Icc (cutoff eps) (A-1)) :=
    (S.z_cont.mono hsub).sub hg
  have hWa : AntitoneOn W (Icc (cutoff eps) (A-1)) := by
    apply anti_from_derivative hWc
    intro s hs
    have hs0 := hcutp.trans hs.1
    have hsA : s ∈ Ioo (0:ℝ) A := ⟨hs0,by linarith [hs.2]⟩
    have hx : 1≤A-s := by linarith [hs.2]
    have hxA : A-s<A := by linarith
    have hg := plus_far_gap_integrand hA hx hxA
    have hPlo := plus_speed_gap he.le (by linarith : 0≤A) S s ⟨hs0.le,hsA.2.le⟩
    have hPlo' : vdpF A-vdpF (A-s)≤S.p s := hPlo
    have hq1 : (A-s)/S.p s≤(A-s)/(vdpF A-vdpF (A-s)) :=
      div_le_div_of_nonneg_left (by linarith) hg.1 hPlo'
    have hq2 := hg.2
    rw [show A-(A-s)=s by ring] at hq2
    have hzup := branch_zder_upper he.le (by linarith : 0≤A) S s hsA
    have hd : HasDerivAt W
        ((A-s)/S.p s-eps*(A-s)*S.z s/(S.p s)^2-(2/(3*s)+1/4)) s :=
      (S.z_ode s hsA).sub (deriv_farPrimitive hs0)
    exact ⟨_,by linarith [hq1.trans hq2],hd⟩
  have hh := hWa ⟨le_rfl,hcut.le⟩ ⟨hcut.le,le_rfl⟩ hcut.le
  change S.z (A-1)-farPrimitive (A-1)≤S.z (cutoff eps)-farPrimitive (cutoff eps) at hh
  unfold farPrimitive at hh
  linarith

noncomputable def latePrimitive (A s : ℝ) : ℝ := (3/2:ℝ)*(A*s-s^2/2)

theorem deriv_latePrimitive (A s : ℝ) :
    HasDerivAt (latePrimitive A) ((3/2:ℝ)*(A-s)) s := by
  unfold latePrimitive
  have hl := (hasDerivAt_id s).const_mul A
  have hq := (hasDerivAt_pow 2 s).div_const (2:ℝ)
  convert (hl.sub hq).const_mul (3/2:ℝ) using 1
  norm_num
  ring

/-- For x≤1, the lower speed 2/3 gives at most 3/4 further sensitivity. -/
theorem plus_late_gain {eps A : ℝ} (he : 0<eps) (hA : 2≤A)
    (S : ShootingBranch eps A 1) :
    S.z A≤S.z (A-1)+(3:ℝ)/4 := by
  let W : ℝ → ℝ := fun s => S.z s-latePrimitive A s
  have hsub : Icc (A-1) A ⊆ Icc (0:ℝ) A :=
    Icc_subset_Icc (by linarith) le_rfl
  have hg : Continuous (latePrimitive A) := by unfold latePrimitive; fun_prop
  have hWc : ContinuousOn W (Icc (A-1) A) := (S.z_cont.mono hsub).sub hg.continuousOn
  have hWa : AntitoneOn W (Icc (A-1) A) := by
    apply anti_from_derivative hWc
    intro s hs
    have hsA : s ∈ Ioo (0:ℝ) A := ⟨by linarith [hs.1],hs.2⟩
    have hx0 : 0≤A-s := sub_nonneg.mpr hs.2.le
    have hx1 : A-s≤1 := by linarith [hs.1]
    have hgl := plus_late_gap hA hx0 hx1
    have hPlo := plus_speed_gap he.le (by linarith : 0≤A) S s ⟨hsA.1.le,hs.2.le⟩
    have hPlo' : vdpF A-vdpF (A-s)≤S.p s := hPlo
    have hP23 : (2:ℝ)/3≤S.p s := hgl.trans hPlo'
    have hq1 : (A-s)/S.p s≤(A-s)/((2:ℝ)/3) :=
      div_le_div_of_nonneg_left hx0 (by norm_num) hP23
    have hq2 : (A-s)/((2:ℝ)/3)=(3/2:ℝ)*(A-s) := by ring
    have hzup := branch_zder_upper he.le (by linarith : 0≤A) S s hsA
    have hd : HasDerivAt W
        ((A-s)/S.p s-eps*(A-s)*S.z s/(S.p s)^2-(3/2:ℝ)*(A-s)) s :=
      (S.z_ode s hsA).sub (deriv_latePrimitive A s)
    exact ⟨_,by linarith [hq1.trans_eq hq2],hd⟩
  have hle : A-1≤A := by linarith
  have hh := hWa ⟨le_rfl,hle⟩ ⟨hle,le_rfl⟩ hle
  change S.z A-latePrimitive A A≤S.z (A-1)-latePrimitive A (A-1) at hh
  have hdiff : latePrimitive A A-latePrimitive A (A-1)=(3:ℝ)/4 := by
    unfold latePrimitive
    ring
  linarith

theorem log369_160_lt_17_20 : Real.log (369/160:ℝ)<17/20 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<369/160)).2
  have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤17/20) 4
  have hh : (369:ℝ)/160 <
      ∑ i ∈ Finset.range 4, ((17:ℝ)/20)^i/(Nat.factorial i:ℝ) := by
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]
  exact hh.trans_le hp

/-- Complete plus sensitivity bound from its unscaled shooting ODE.
No improper integral or numerical approximation is assumed. -/
theorem physical_plus_upper {eps A : ℝ} (he : 0<eps) (he400 : eps≤1/400)
    (hA : 2≤A) (hAup : A<81/40) (S : ShootingBranch eps A 1) :
    S.z A < 3-(2/3:ℝ)*Real.log eps := by
  have hnear := plus_near_gain he he400 hA hAup.le S
  have hfar := plus_far_gain he he400 hA S
  have hlate := plus_late_gain he hA S
  have hA1 : 0<A-1 := by linarith
  have hlogid : Real.log (A-1)-Real.log (cutoff eps)=
      Real.log ((9/4:ℝ)*(A-1))-Real.log eps := by
    rw [show cutoff eps=(4/9:ℝ)*eps by unfold cutoff; ring,
      Real.log_mul (by norm_num) he.ne',Real.log_mul (by norm_num) hA1.ne']
    have hh := Real.log_inv (4/9:ℝ)
    rw [show (4/9:ℝ)⁻¹=9/4 by norm_num] at hh
    linarith
  rw [hlogid] at hfar
  have hlog : Real.log ((9/4:ℝ)*(A-1))<17/20 :=
    (Real.log_lt_log (by positivity) (by linarith : (9/4:ℝ)*(A-1)<369/160)).trans
      log369_160_lt_17_20
  have hlin : (A-1-cutoff eps)/4<41/160 := by
    linarith [cutoff_pos he]
  have hc : (270:ℝ)/199+(2/3)*(17/20)+41/160+3/4<3 := by norm_num
  linarith

#print axioms plus_near_gain
#print axioms plus_far_gain
#print axioms plus_late_gain
#print axioms physical_plus_upper

end VdpStrong
