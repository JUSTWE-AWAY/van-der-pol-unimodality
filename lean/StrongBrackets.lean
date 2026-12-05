import PhysicalClosure
import BarrierComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option Elab.async false

namespace VdPUnimodality

open Set VdpStrong

noncomputable section

private theorem sqrt3_lt_two : Real.sqrt 3 < (2:ℝ) := by
  apply (sq_lt_sq₀ (Real.sqrt_nonneg 3) (by norm_num)).mp
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

private def postFold (x : ℝ) : ℝ := vdpF x+2/3

private theorem postFold_nonneg {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    0 ≤ postFold x := by
  have he : postFold x = (1-x)^2*(2+x)/3 := by unfold postFold vdpF; ring
  rw [he]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [h.1])) (by norm_num)

private theorem postFold_spatial_deriv (a s : ℝ) :
    HasDerivAt (fun s => postFold (a-s)) (1-(a-s)^2) s := by
  have h := ((deriv_vdpF (a-s)).add_const (2/3)).scomp s ((hasDerivAt_id' s).const_sub a)
  convert h using 1
  · rfl
  · norm_num [smul_eq_mul]

private theorem postFold_decreases :
    AntitoneOn postFold (Icc (0:ℝ) 1) := by
  apply VdpStrong.anti_from_derivative (w:=postFold) (by
    unfold postFold vdpF
    fun_prop)
  intro x hx
  have hsq := (sq_le_sq₀ hx.1.le (by norm_num : (0:ℝ) ≤ 1)).2 hx.2.le
  exact ⟨_,by linarith,(deriv_vdpF x).add_const (2/3)⟩

/-- In the forward shooting branch, the scaled speed at the section
is bounded below by 2/3. -/
private theorem forward_section_lower {e a : ℝ} (he : 0≤e) (ha : 2≤a)
    (S : ShootingBranch e a (-1)) : (2/3:ℝ) ≤ S.p a := by
  let E := fun s => S.p s-postFold (a-s)
  have hsub : Icc (a-1) a ⊆ Icc (0:ℝ) a := Icc_subset_Icc_left (by linarith)
  have hf : Continuous (fun s => postFold (a-s)) := by unfold postFold vdpF; fun_prop
  have hm : MonotoneOn E (Icc (a-1) a) := by
    apply VdpStrong.mono_from_derivative ((S.p_cont.mono hsub).sub hf.continuousOn)
    intro s hs
    have hp : s ∈ Ioo (0:ℝ) a := ⟨(show 0 ≤ a-1 by linarith).trans_lt hs.1,hs.2⟩
    refine ⟨e*(a-s)/S.p s,div_nonneg (mul_nonneg he (sub_nonneg.mpr hs.2.le))
      (S.p_pos s hp).le,?_⟩
    convert (S.p_ode s hp).fun_sub (postFold_spatial_deriv a s) using 1
    ring
  have hp0 : 0 < S.p (a-1) := S.p_pos _ ⟨by linarith,by linarith⟩
  have hd := hm ⟨le_rfl,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)
  change S.p (a-1)-postFold (a-(a-1)) ≤ S.p a-postFold (a-a) at hd
  norm_num [postFold,vdpF] at hd
  linarith

/-- At A=2 the backward scaled speed is no more than 2/3+2√ε.
The positive energy defect can be compared without integrating a singular RHS. -/
private theorem backward_at_two {e : ℝ} (he : 0≤e) (S : ShootingBranch e 2 1) :
    S.p 2 ≤ 2/3+2*Real.sqrt e := by
  let E := fun s => S.p s-plusGap 2 s
  let W := fun s => (E s)^2+e*(2-s)^2
  have hg : Continuous (plusGap 2) := by unfold plusGap vdpF; fun_prop
  have hc : ContinuousOn E (Icc 0 2) := S.p_cont.sub hg.continuousOn
  have hf : Continuous (fun s : ℝ => e*(2-s)^2) := by fun_prop
  have hE (s : ℝ) (hs : s ∈ Icc (0:ℝ) 2) : 0≤E s :=
    sub_nonneg.mpr (plus_speed_gap he (by norm_num) S s hs)
  have hg' (s : ℝ) (hs : s∈Icc (0:ℝ) 2) : 0≤plusGap 2 s := by
    have heq : plusGap 2 s=s*(3-s)^2/3 := by unfold plusGap vdpF; ring
    rw [heq]
    exact div_nonneg (mul_nonneg hs.1 (sq_nonneg _)) (by norm_num)
  have hmon : AntitoneOn W (Icc 0 2) := by
    apply VdpStrong.anti_from_derivative ((hc.pow 2).add hf.continuousOn)
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have hu := S.p_pos s hs
    have h := (S.p_ode s hs).sub (deriv_plusGap 2 s)
    have h' : HasDerivAt E (e*(2-s)/S.p s) s := by convert h using 1; ring
    have h'' := (((hasDerivAt_id' s).const_sub 2).pow 2).const_mul e
    have hder : HasDerivAt W (2*e*(2-s)*(E s/S.p s-1)) s := by
      convert (h'.pow 2).fun_add h'' using 1
      norm_num
      ring
    have hle : E s≤S.p s := sub_le_self _ (hg' s hs')
    have hval := sub_nonpos.mpr ((div_le_one₀ hu).mpr hle)
    exact ⟨_,mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num) he) (sub_nonneg.mpr hs.2.le)) hval,hder⟩
  have h := hmon (show (0:ℝ) ∈ Icc 0 2 by norm_num) (show (2:ℝ) ∈ Icc 0 2 by norm_num)
    (by norm_num : (0:ℝ)≤2)
  have h0 : E 0=0 := by simp [E,S.p_zero,plusGap]
  change E 2^2+e*(2-2)^2 ≤ E 0^2+e*(2-0)^2 at h
  have hb : E 2 ≤ 2*Real.sqrt e := by
    apply (sq_le_sq₀ (hE 2 (by norm_num)) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt he]
    norm_num [h0] at h ⊢
    linarith
  have heq : plusGap 2 2=(2/3:ℝ) := by norm_num [plusGap,vdpF]
  change S.p 2-plusGap 2 2 ≤ _ at hb
  rw [heq] at hb
  linarith

private theorem strong_spatial_negative (N : SmoothNormalizedFamily) {e : ℝ}
    (he : 0<e) (hb : e≤1/400) :
    HasDerivAt (N.spatialMismatch 2)
      (N.epsilonSensitivity 2 1 e 2-N.epsilonSensitivity 2 (-1) e 2) e ∧
      N.epsilonSensitivity 2 1 e 2-N.epsilonSensitivity 2 (-1) e 2 < 0 := by
  let m := (Real.sqrt e)⁻¹
  let α := e^(1/3:ℝ)
  have hme : 20≤m := by
    have hs : Real.sqrt e≤(1/20:ℝ) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg e) (by norm_num)).mp
      rw [Real.sq_sqrt he.le]
      norm_num
      exact hb
    unfold m
    rw [← one_div]
    apply (le_div_iff₀ (Real.sqrt_pos.mpr he)).mpr
    linarith
  have ha0 : 0<α := Real.rpow_pos_of_pos he _
  have hae : α^3=e := by
    unfold α
    rw [← Real.rpow_natCast,← Real.rpow_mul he.le]
    norm_num
  have hr : α^3*m^2=1 := by
    unfold m
    rw [hae,inv_pow,Real.sq_sqrt he.le,mul_inv_cancel₀ he.ne']
  have he' : 0<α^3 := hae.symm ▸ he
  have ha := sqrt3_lt_two
  have h := physical_sensitivity_compare20 ha0 hme hr (by norm_num : (2:ℝ)≤2)
    (by norm_num) (N.spatialBranch ha he' : ShootingBranch (α^3) 2 1)
    (N.spatialBranch ha he' : ShootingBranch (α^3) 2 (-1))
  change N.epsilonSensitivity 2 1 (α^3) 2 < N.epsilonSensitivity 2 (-1) (α^3) 2 at h
  rw [hae] at h
  exact ⟨N.spatial_mismatch_derivative ha he,sub_neg.mpr h⟩

theorem strong_lower_bracket (N : SmoothNormalizedFamily) {m : ℝ} (hm : 20≤m) :
    N.G (m,2)≤0 := by
  have h0 : 0<m := by linarith
  let e := (m^2)⁻¹
  let R := N.spatialMismatch 2
  have he : 0<e := inv_pos.mpr (pow_pos h0 2)
  have he' : e≤1/400 := by
    unfold e
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hb (x : ℝ) (hx : 0<x) : R x ≤ 2*Real.sqrt x := by
    have hp := backward_at_two hx.le (N.spatialBranch sqrt3_lt_two hx)
    have hn := forward_section_lower hx.le (by norm_num : (2:ℝ)≤2)
      (N.spatialBranch sqrt3_lt_two hx)
    change N.spatialSpeed 2 1 (2,x) ≤ _ at hp
    change _ ≤ N.spatialSpeed 2 (-1) (2,x) at hn
    unfold R SmoothNormalizedFamily.spatialMismatch
    linarith
  have hr : R e≤0 := by
    by_contra! h
    let δ := min (e/2) ((R e)^2/16)
    have hδ : 0<δ := lt_min (by positivity) (by positivity)
    have hδe : δ≤e := (min_le_left _ _).trans (by linarith)
    have hh : AntitoneOn R (Icc δ e) := by
      apply VdpStrong.anti_from_derivative
      · intro t ht
        exact (N.spatial_mismatch_derivative sqrt3_lt_two (hδ.trans_le ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        have hc := strong_spatial_negative N (hδ.trans ht.1) (ht.2.le.trans he')
        exact ⟨_,hc.2.le,hc.1⟩
    have hp : Real.sqrt δ≤R e/4 := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt hδ.le]
      have heq : (R e/4)^2=(R e)^2/16 := by ring
      rw [heq]
      exact min_le_right _ _
    have hu := hh ⟨le_rfl,hδe⟩ ⟨hδe,le_rfl⟩ hδe
    linarith [hb δ hδ]
  rw [N.mismatch_scaling (by norm_num : (0:ℝ)<2) h0]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hr

set_option maxHeartbeats 1500000 in
private theorem forward_section_upper {m a : ℝ} (hm : 20≤m) (ha : 2≤a)
    (S : ShootingBranch ((m^2)⁻¹) a (-1)) : m*S.p a ≤ (2/3)*m+5/4 := by
  let V : ℝ→ℝ := fun s => m*S.p s
  let c : ℝ := 9/8
  let k : ℝ := 1/4
  let b : ℝ := 3/5
  have hm0 : 0<m := by linarith
  have hk : 0<k := by norm_num [k]
  have hc1 : (1:ℝ)<c := by norm_num [c]
  have hca : c<a := (by norm_num [c] : c < 2).trans_le ha
  have hb0 : 0<b := by norm_num [b]
  have hb1 : b<1 := by norm_num [b]
  have hV_c : ContinuousOn V (Icc (0:ℝ) a) := S.p_cont.const_mul m
  have hV_p (s : ℝ) (hs : s ∈ Ioo (0:ℝ) a) : 0<V s := mul_pos hm0 (S.p_pos s hs)
  have hV_d (s : ℝ) (hs : s ∈ Ioo (0:ℝ) a) :
      HasDerivAt V ((a-s)/V s-m*((a-s)^2-1)) s := by
    have h := (S.p_ode s hs).const_mul m
    convert h using 1
    unfold V
    field_simp [hm0.ne',(S.p_pos s hs).ne']
    ring
  have hkV : V (a-c)≤k := by
    have h := OdaniCompact.nonpositive_of_deriv_nonpos_when_pos
      (l:=0) (r:=a-c) (e:=fun s => V s-k)
      ((hV_c.mono (Icc_subset_Icc_right (by linarith))).sub continuousOn_const)
      (fun s hs => ((hV_d s ⟨hs.1,by linarith [hs.2]⟩).sub_const k).differentiableAt)
      ?_ (by simpa [V,S.p_zero] using hk.le) (a-c) ⟨sub_nonneg.mpr hca.le,le_rfl⟩
    · exact sub_nonpos.mp h
    · intro s hs hu
      have hs' : s ∈ Ioo (0:ℝ) a := ⟨hs.1,by linarith [hs.2]⟩
      rw [((hV_d s hs').sub_const k).deriv]
      have hx : c ≤ a-s := by linarith [hs.2]
      have hx0 : 0≤a-s := sub_nonneg.mpr hs'.2.le
      have hsq := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1) hx0).mpr (hc1.le.trans hx)
      have hf : 0≤(a-s)^2-1 := by linarith
      have hprod := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ c*(a-s)+1 by positivity)
      have hbase : a-s ≤ 20*k*((a-s)^2-1) := by
        norm_num [c,k] at hprod ⊢
        nlinarith only [hprod,hf]
      have h0 : a-s ≤ m*((a-s)^2-1)*k := by
        have hq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hk.le) hf
        linarith only [hbase,hq,mul_assoc m k ((a-s)^2-1),
          mul_comm k ((a-s)^2-1),mul_assoc m ((a-s)^2-1) k]
      have hval : k < V s := sub_pos.mp hu
      have hh := (div_le_div_of_nonneg_left hx0 hk hval.le).trans ((div_le_iff₀ hk).mpr h0)
      exact sub_nonpos.mpr hh
  let W := fun s => (V s)^2+(a-s)^2
  have hW : AntitoneOn W (Icc (a-c) (a-1)) := by
    apply VdpStrong.anti_from_derivative
      (((hV_c.mono (Icc_subset_Icc (by linarith) (by linarith))).pow 2).add (by fun_prop))
    intro s hs
    have hs' : s ∈ Ioo (0:ℝ) a := ⟨(sub_nonneg.mpr hca.le).trans_lt hs.1,by linarith [hs.2]⟩
    have hx : (1:ℝ)≤a-s := by linarith [hs.2]
    have hf := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1) (by linarith)).mpr hx
    have hf' : 0 ≤ (a-s)^2-1 := by linarith
    have hnn : 0 ≤ 2*m*((a-s)^2-1)*V s :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm0.le) hf') (hV_p s hs').le
    refine ⟨-(2*m*((a-s)^2-1)*V s),neg_nonpos.mpr hnn,?_⟩
    have h := ((hV_d s hs').pow 2).fun_add (((hasDerivAt_id' s).const_sub a).pow 2)
    convert h using 1
    norm_num
    field_simp [(hV_p s hs').ne']
    ring
  have hfold : (V (a-1))^2+1≤k^2+c^2 := by
    have ha' : a-c≤a-1 := by linarith
    have hh := hW ⟨le_rfl,ha'⟩ ⟨ha',le_rfl⟩ ha'
    have hs := (sq_le_sq₀ (hV_p _ ⟨by linarith,by linarith⟩).le hk.le).mpr hkV
    unfold W at hh
    nlinarith only [hh,hs]
  let E : ℝ→ℝ := fun s => V s-m*postFold (a-s)
  have hsub : Icc (a-1) a ⊆ Icc (0:ℝ) a := Icc_subset_Icc_left (by linarith)
  have hE_c : ContinuousOn E (Icc (a-1) a) :=
    (hV_c.mono hsub).sub (by unfold postFold vdpF; fun_prop)
  have hE_d (s : ℝ) (hs : s ∈ Ioo (a-1) a) : HasDerivAt E ((a-s)/V s) s := by
    have hs' : s ∈ Ioo (0:ℝ) a := ⟨(by linarith : 0≤a-1).trans_lt hs.1,hs.2⟩
    convert (hV_d s hs').fun_sub ((postFold_spatial_deriv a s).const_mul m) using 1
    ring
  have hE_m : MonotoneOn E (Icc (a-1) a) := by
    apply VdpStrong.mono_from_derivative hE_c
    intro s hs
    have hs' : s ∈ Ioo (0:ℝ) a := ⟨(by linarith : 0≤a-1).trans_lt hs.1,hs.2⟩
    exact ⟨_,div_nonneg (sub_nonneg.mpr hs.2.le) (hV_p s hs').le,hE_d s hs⟩
  have hE0 : E (a-1)=V (a-1) := by
    unfold E
    rw [show a-(a-1)=1 by ring]
    norm_num [postFold,vdpF]
  have hE_p (s : ℝ) (hs : s ∈ Icc (a-1) a) : 0≤E s := by
    have hU := hE_m ⟨le_rfl,by linarith⟩ hs hs.1
    rw [hE0] at hU
    exact (hV_p _ ⟨by linarith,by linarith⟩).le.trans hU
  have hE_l (s : ℝ) (hs : s ∈ Icc (a-1) a) : E s≤V s :=
    sub_le_self _ (mul_nonneg hm0.le (postFold_nonneg ⟨by linarith [hs.2],by linarith [hs.1]⟩))
  let W₁ := fun s => (E s)^2+(a-s)^2
  have hW₁ : AntitoneOn W₁ (Icc (a-1) (a-b)) := by
    apply VdpStrong.anti_from_derivative
      (((hE_c.mono (Icc_subset_Icc_right (by linarith))).pow 2).add (by fun_prop))
    intro s hs
    have hs' : s ∈ Ioo (a-1) a := ⟨hs.1,by linarith [hs.2]⟩
    have hp := hV_p s ⟨(by linarith : 0≤a-1).trans_lt hs.1,hs'.2⟩
    have hz := (div_le_one₀ hp).mpr (hE_l s (Ioo_subset_Icc_self hs'))
    refine ⟨2*(a-s)*(E s/V s-1),
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (sub_nonneg.mpr hs'.2.le)) (sub_nonpos.mpr hz),?_⟩
    have h := ((hE_d s hs').pow 2).fun_add (((hasDerivAt_id' s).const_sub a).pow 2)
    convert h using 1
    norm_num
    ring
  have hbE : E (a-b)≤1 := by
    have hL : a-1≤a-b := by linarith
    have hh := hW₁ ⟨le_rfl,hL⟩ ⟨hL,le_rfl⟩ hL
    unfold W₁ at hh
    rw [hE0] at hh
    have h := hE_p (a-b) ⟨hL,by linarith⟩
    have hs : (E (a-b))^2 ≤ (1:ℝ)^2 := by
      have hval : k^2+c^2-b^2 ≤ (1:ℝ)^2 := by norm_num [b,c,k]
      nlinarith only [hh,hfold,hval]
    exact (sq_le_sq₀ h (by norm_num)).mp hs
  let D := fun s => E s-(5/12:ℝ)*s
  have hD : AntitoneOn D (Icc (a-b) a) := by
    have hsub' : Icc (a-b) a ⊆ Icc (a-1) a := Icc_subset_Icc_left (by linarith)
    apply VdpStrong.anti_from_derivative ((hE_c.mono hsub').sub (by fun_prop))
    intro s hs
    have hs' : s ∈ Ioo (a-1) a := ⟨(show a-1≤a-b by linarith).trans_lt hs.1,hs.2⟩
    have hx : a-s≤b := by linarith [hs.1]
    have hx0 : 0≤a-s := by linarith [hs.2]
    have hF := postFold_decreases ⟨hx0,hx.trans hb1.le⟩ ⟨hb0.le,hb1.le⟩ hx
    have hFpos : 0<postFold b := by norm_num [postFold,vdpF,b]
    have hMb : 20*postFold b≤V s := by
      have hp := hE_p s (Ioo_subset_Icc_self hs')
      change 0≤V s-m*postFold (a-s) at hp
      exact (mul_le_mul hm hF hFpos.le hm0.le).trans (sub_nonneg.mp hp)
    have hnum := div_le_div₀ hb0.le hx (mul_pos (by norm_num) hFpos) hMb
    have hnum' : b/(20*postFold b) ≤ (5/12:ℝ) := by norm_num [postFold,vdpF,b]
    have h := (hE_d s hs').fun_sub ((hasDerivAt_id' s).const_mul (5/12))
    refine ⟨_,sub_nonpos.mpr (hnum.trans hnum'),?_⟩
    change HasDerivAt (fun t => E t-(5/12:ℝ)*t) ((a-s)/V s-5/12) s
    simpa only [mul_one] using h
  have hh : a-b ≤ a := sub_le_self _ hb0.le
  have hlast := hD ⟨le_rfl,hh⟩ ⟨hh,le_rfl⟩ hh
  change E a-(5/12:ℝ)*a ≤ E (a-b)-(5/12:ℝ)*(a-b) at hlast
  have hfinal : E a≤5/4 := by dsimp only [b] at hlast; linarith
  change V a ≤ _
  unfold E at hfinal
  norm_num [postFold,vdpF] at hfinal
  linarith

theorem strong_upper_bracket (N : SmoothNormalizedFamily) {m : ℝ} (hm : 20≤m) :
    0<N.G (m,81/40) := by
  let a : ℝ := 81/40
  have hm0 : 0<m := by linarith
  have ha : 2≤a := by norm_num [a]
  have ha0 : 0<a := by linarith
  have ha₁ := sqrt3_lt_two.trans_le ha
  let e := (m^2)⁻¹
  have he : 0<e := inv_pos.mpr (pow_pos hm0 2)
  have hp := plus_speed_gap he.le ha0.le (N.spatialBranch ha₁ he) a ⟨ha0.le,le_rfl⟩
  change plusGap a a≤N.spatialSpeed a 1 (a,e) at hp
  have hn := forward_section_upper hm ha (N.spatialBranch ha₁ he)
  change m*N.spatialSpeed a (-1) (a,e)≤(2/3)*m+5/4 at hn
  have hv : plusGap a a=vdpF a := by simp [plusGap,vdpF]
  rw [hv] at hp
  have hgap : 5/4 < m*(vdpF a-2/3) := by
    norm_num [vdpF,a]
    linarith
  have hl := mul_le_mul_of_nonneg_left hp hm0.le
  have hmul : m*N.spatialSpeed a (-1) (a,e)<m*N.spatialSpeed a 1 (a,e) := by
    linarith only [hn,hgap,hl,mul_sub m (vdpF a) (2/3),mul_comm m ((2/3):ℝ)]
  have hlt := lt_of_mul_lt_mul_left hmul hm0.le
  rw [N.mismatch_scaling ha0 hm0]
  exact mul_pos (div_pos hm0 ha0) (sub_pos.mpr hlt)

theorem strong_end_brackets (N : SmoothNormalizedFamily) : StrongEndBrackets N :=
  fun _ hm => ⟨strong_lower_bracket N hm,strong_upper_bracket N hm⟩

theorem physicalAmplitude_strictUnimodality_from_certificates
    (N : SmoothNormalizedFamily) (hf : FlanksAccepted) (hw : N.WeakThirdBound) :
    ∃ A : ℝ → ℝ, (∀ m > 0, IsVdpAmplitude m (A m)) ∧
      ∃ peak ∈ Ioo (16/5 : ℝ) (17/5), deriv A peak=0 ∧
        StrictMonoOn A (Ioc 0 peak) ∧ StrictAntiOn A (Ici peak) ∧
        IsPositivePeak A peak ∧ (∀ ν, IsPositivePeak A ν → ν=peak) :=
  physicalAmplitude_strictUnimodality_from_bounds N hf hw (strong_end_brackets N)

#print axioms strong_lower_bracket
#print axioms strong_upper_bracket
#print axioms physicalAmplitude_strictUnimodality_from_certificates

end

end VdPUnimodality
