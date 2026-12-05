import TurnEquation
import ShootBarriers
import NormalizedOrbit

set_option Elab.async false

namespace VdPUnimodality

open Filter Set Metric
open scoped Topology

noncomputable section

private theorem join_time_derivatives {f g d : ℝ→ℝ} {l c r : ℝ} (hl : l ≤ c) (hr : c ≤ r)
    (hf : ∀ t ∈ Icc l c, HasDerivWithinAt f (d t) (Icc l c) t)
    (hg : ∀ t ∈ Icc c r, HasDerivWithinAt g (d t) (Icc c r) t)
    (heq : f c=g c) :
    ∀ t ∈ Icc l r, HasDerivWithinAt ((Iic c).piecewise f g) (d t) (Icc l r) t := by
  classical
  let j := (Iic c).piecewise f g
  have left : EqOn j f (Icc l c) := fun t ht => piecewise_eq_of_mem (s:=Iic c) _ _ ht.2
  have right : EqOn j g (Icc c r) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      exact (piecewise_eq_of_mem (s:=Iic c) f g (mem_Iic.mpr le_rfl)).trans heq
    · exact piecewise_eq_of_notMem (s:=Iic c) f g (not_le.mpr h)
  intro t ht
  rcases lt_trichotomy t c with h | he | h
  · have htc : t ∈ Icc l c := ⟨ht.1,h.le⟩
    apply ((hf t htc).congr_of_mem left htc).congr_set
    filter_upwards [eventually_lt_nhds h] with s hs
    exact ⟨fun hs' => ⟨hs'.1,hs.le.trans hr⟩,fun hs' => ⟨hs'.1,hs.le⟩⟩
  · subst t
    have hleft := (hf c ⟨hl,le_rfl⟩).congr_of_mem left ⟨hl,le_rfl⟩
    have hright := (hg c ⟨le_rfl,hr⟩).congr_of_mem right ⟨le_rfl,hr⟩
    rw [← Icc_union_Icc_eq_Icc hl hr]
    exact hleft.union hright
  · have htc : t ∈ Icc c r := ⟨h.le,ht.2⟩
    apply ((hg t htc).congr_of_mem right htc).congr_set
    filter_upwards [eventually_gt_nhds h] with s hs
    exact ⟨fun hs' => ⟨hl.trans hs.le,hs'.2⟩,fun hs' => ⟨hs.le,hs'.2⟩⟩

private theorem choose_turn_segment {m a : ℝ} (C : AnalyticTurn m a) (ha : 0 < a)
    {extra : ℝ → Prop} (he : ∀ᶠ t in 𝓝 (0:ℝ), extra t) :
    ∃ l ∈ Ioo (0:ℝ) 1, extra l ∧
      ∀ t ∈ Icc (0:ℝ) l, 0 < C.speed ((m,a),t) ∧
        HasDerivAt (fun s => C.speed ((m,a),s)) (timeSlope C.speed ((m,a),t)) t ∧
        t*timeSlope C.speed ((m,a),t)+C.speed ((m,a),t) =
          2*(1-t^2)/C.speed ((m,a),t)+positionForcing m a t := by
  have hline : Tendsto (fun t : ℝ => ((m,a),t)) (𝓝 0) (𝓝 ((m,a),0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h := (hline.eventually (C.local_equation ha)).and he
  obtain ⟨δ,hδ,hδf⟩ := Metric.eventually_nhds_iff.mp h
  let l := min (δ/2) (1/2:ℝ)
  have h0 : 0 < l := lt_min (by linarith) (by norm_num)
  have hL : l < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hlδ : l < δ := (min_le_left _ _).trans_lt (by linarith)
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) l) : t ∈ ball (0:ℝ) δ := by
    change dist t 0 < δ
    simpa only [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2.trans_lt hlδ
  refine ⟨l,⟨h0,hL⟩,(hδf (hb l ⟨h0.le,le_rfl⟩)).2,?_⟩
  intro t ht
  have ht' := (hδf (hb t ht)).1
  refine ⟨ht'.1,ht'.2.1,?_⟩
  exact ht'.2.2.trans (by unfold positionForcing; ring)

private theorem extend_turn_segment {m a l ρ : ℝ} {b db : ℝ → ℝ} (C : AnalyticTurn m a)
    (hl : l ∈ Ioo (0:ℝ) 1)
    (hC : ∀ t ∈ Icc (0:ℝ) l, 0 < C.speed ((m,a),t) ∧
      HasDerivAt (fun s => C.speed ((m,a),s)) (timeSlope C.speed ((m,a),t)) t ∧
      t*timeSlope C.speed ((m,a),t)+C.speed ((m,a),t) =
        2*(1-t^2)/C.speed ((m,a),t)+positionForcing m a t)
    (hρ : 0 < ρ) (hb : ContinuousOn b (Icc l 1))
    (hfloor : ∀ t ∈ Icc l 1, ρ ≤ b t)
    (hbar : ∀ t ∈ Ioo l 1, HasDerivAt b (db t) t ∧ db t ≤ positionNumerator t/b t+positionForcing m a t)
    (hstart : b l ≤ l*C.speed ((m,a),l)) :
    Nonempty (NormalizedShoot m a) := by
  let u : ℝ → ℝ := fun t => C.speed ((m,a),t)
  let du : ℝ → ℝ := fun t => timeSlope C.speed ((m,a),t)
  let f := positionForcing m a
  obtain ⟨w,hw₀,hw⟩ := positive_extension hl.1.le hl.2.le hρ (positionForcing_continuous m a).continuousOn
    hb hfloor hbar hstart
  let v : ℝ → ℝ := fun t => w t/t
  let dv : ℝ → ℝ := fun t => ((positionNumerator t/w t+f t)*t-w t)/t^2
  have hv0 : u l=v l := by
    unfold v
    rw [hw₀]
    change u l = l*u l/l
    rw [mul_comm,mul_div_cancel_right₀ _ hl.1.ne']
  have hp (t : ℝ) (ht : t ∈ Icc l 1) : 0 < w t :=
    hρ.trans_le ((hfloor t ht).trans (hw t ht).1)
  have hdv (t : ℝ) (ht : t ∈ Icc l 1) : HasDerivWithinAt v (dv t) (Icc l 1) t := by
    simpa only [v,dv,f,mul_one] using
      ((hw t ht).2.fun_div (hasDerivAt_id' t).hasDerivWithinAt (hl.1.trans_le ht.1).ne')
  have hvEq (t : ℝ) (ht : t ∈ Icc l 1) :
      t*dv t+v t = 2*(1-t^2)/v t+f t := by
    unfold dv v positionNumerator
    field_simp [(hl.1.trans_le ht.1).ne',(hp t ht).ne']
    ring
  have hv1 : du l=dv l := by
    have hL := (hC l ⟨hl.1.le,le_rfl⟩).2.2
    change l*du l+u l=2*(1-l^2)/u l+f l at hL
    rw [hv0] at hL
    have hEq := hvEq l ⟨le_rfl,hl.2.le⟩
    exact mul_left_cancel₀ hl.1.ne' (by linarith)
  classical
  let U := (Iic l).piecewise u v
  let D := (Iic l).piecewise du dv
  have hleft {t : ℝ} (ht : t ≤ l) : U t=u t ∧ D t=du t :=
    ⟨piecewise_eq_of_mem (s:=Iic l) u v ht,piecewise_eq_of_mem (s:=Iic l) du dv ht⟩
  have hright {t : ℝ} (ht : l ≤ t) : U t=v t ∧ D t=dv t := by
    rcases ht.eq_or_lt with he | h
    · subst t
      have h := hleft (t:=l) le_rfl
      exact ⟨h.1.trans hv0,h.2.trans hv1⟩
    · exact ⟨piecewise_eq_of_notMem (s:=Iic l) u v h.not_ge,
        piecewise_eq_of_notMem (s:=Iic l) du dv h.not_ge⟩
  refine ⟨⟨U,D,?_,?_,?_⟩⟩
  · intro t ht
    rcases le_total t l with hx | hx
    · rw [(hleft hx).1]
      exact (hC t ⟨ht.1,hx⟩).1
    · rw [(hright hx).1]
      exact div_pos (hp t ⟨hx,ht.2⟩) (hl.1.trans_le hx)
  · apply join_time_derivatives hl.1.le hl.2.le _ _ hv0
    · intro t ht
      rw [(hleft ht.2).2]
      exact (hC t ht).2.1.hasDerivWithinAt
    · intro t ht
      rw [(hright ht.1).2]
      exact hdv t ht
  · intro t ht
    have hf' : positionForcing m a t = -(2*m*(a^2*(1-t^2)^2-1)*t) := by unfold positionForcing; ring
    rcases le_total t l with hx | hx
    · rw [(hleft hx).1,(hleft hx).2,sub_eq_add_neg,← hf']
      exact (hC t ⟨ht.1,hx⟩).2.2
    · rw [(hright hx).1,(hright hx).2,sub_eq_add_neg,← hf']
      exact hvEq t ⟨hx,ht.2⟩

private theorem harmonic_shoot (a : ℝ) : Nonempty (NormalizedShoot 0 a) := by
  let U : ℝ → ℝ := fun t => Real.sqrt (2-t^2)
  have hRad (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < 2-t^2 := by
    have h := (sq_le_sq₀ ht.1 (by norm_num : (0:ℝ) ≤ 1)).mpr ht.2
    linarith
  refine ⟨⟨U,(fun t => -t/U t),fun t ht => Real.sqrt_pos.mpr (hRad t ht),?_,?_⟩⟩
  · intro t ht
    have h := (Real.hasDerivAt_sqrt (hRad t ht).ne').scomp t ((hasDerivAt_pow 2 t).const_sub 2)
    apply HasDerivAt.hasDerivWithinAt
    convert h using 1
    · rfl
    · rw [smul_eq_mul]
      unfold U
      norm_num
      ring
  · intro t ht
    have h := Real.sq_sqrt (hRad t ht).le
    have hu : U t ≠ 0 := (Real.sqrt_pos.mpr (hRad t ht)).ne'
    norm_num
    field_simp
    change -t^2+(Real.sqrt (2-t^2))^2 = 2*(1-t^2)
    rw [h]
    ring

/-- For each physical damping and each amplitude above √3, there is a
positive normalized shoot all the way to the section, including both
endpoints. The analyticity of the complete parameter family is separate. -/
theorem exists_normalized_shoot (m a : ℝ) (ha : Real.sqrt 3 < a) :
    Nonempty (NormalizedShoot m a) := by
  have ha0 : 0<a := (Real.sqrt_nonneg 3).trans_lt ha
  obtain ⟨C⟩ := exists_analytic_turn m a ha0
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · let e : ℝ → ℝ := fun t => (-m)*t*(a^2*(1-t^2+t^4/3)-1)
    have hc : ContinuousAt (fun t => C.speed ((m,a),t)-e t) 0 := by
      have hL : ContinuousAt (fun t : ℝ => ((m,a),t)) 0 := continuousAt_const.prodMk continuousAt_id
      apply (ContinuousAt.comp (f:=fun t : ℝ => ((m,a),t)) C.speedSmooth.continuousAt hL).sub
      unfold e
      fun_prop
    have he0 : 0 < C.speed ((m,a),0)-e 0 := by
      rw [C.speedOrigin]
      simp [e,Real.sqrt_pos]
    have he := hc.tendsto.eventually (eventually_gt_nhds he0)
    obtain ⟨l,hl,hstart,hC⟩ := choose_turn_segment C ha0 he
    have ha2 := (sq_lt_sq₀ (Real.sqrt_nonneg 3) ha0.le).mpr ha
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at ha2
    have hPos := backward_lower_positive hm ha2 hl.1 (t:=l) ⟨le_rfl,hl.2.le⟩
    apply extend_turn_segment C hl hC hPos.1 (b:=backward_lower_scaled m a) (db:=positionForcing m a)
    · unfold backward_lower_scaled
      fun_prop
    · exact fun t ht => (backward_lower_positive hm ha2 hl.1 ht).2
    · intro t ht
      have ht' := Ioo_subset_Icc_self ht
      have hpos := backward_lower_positive hm ha2 hl.1 ht'
      refine ⟨backward_lower_derivative m a t,?_⟩
      have hts := (sq_le_sq₀ (hl.1.le.trans ht'.1) (by norm_num : (0:ℝ) ≤ 1)).mpr ht'.2
      have hn : 0 ≤ positionNumerator t := by
        unfold positionNumerator
        exact mul_nonneg (mul_nonneg (by norm_num) (hl.1.le.trans ht'.1)) (by linarith)
      exact le_add_of_nonneg_left (div_nonneg hn (hpos.1.le.trans hpos.2))
    · have hval : backward_lower_scaled m a l=l*e l := by unfold backward_lower_scaled e; ring
      rw [hval]
      exact mul_le_mul_of_nonneg_left (sub_pos.mp hstart).le hl.1.le
  · exact harmonic_shoot a
  · obtain ⟨l,hl,_,hC⟩ := choose_turn_segment C ha0 (extra:=fun _ => True) (by simp)
    obtain ⟨e,he,heU,hbar⟩ := forward_lower_speed hm hl.1 (hC l ⟨hl.1.le,le_rfl⟩).1
    apply extend_turn_segment C hl hC (mul_pos hl.1 he) (b:=fun t => t*e) (db:=fun _ => e)
    · exact (continuous_id.mul_const e).continuousOn
    · exact fun t ht => mul_le_mul_of_nonneg_right ht.1 he.le
    · intro t ht
      exact ⟨by simpa only [one_mul] using (hasDerivAt_id' t).mul_const e,
        hbar t (Ioo_subset_Icc_self ht)⟩
    · exact mul_le_mul_of_nonneg_left heU hl.1.le

theorem NormalizedShoot.initial_speed {m a : ℝ} (S : NormalizedShoot m a) :
    S.u 0 = Real.sqrt 2 := by
  have hu := S.positive 0 (by norm_num)
  have h := S.equation 0 (by norm_num)
  norm_num at h
  have hsq := (eq_div_iff hu.ne').mp h
  apply (sq_eq_sq₀ hu.le (Real.sqrt_nonneg 2)).mp
  rw [Real.sq_sqrt (by norm_num),pow_two,hsq]

private theorem NormalizedShoot.residual {m a : ℝ} (S : NormalizedShoot m a) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    OdaniCompact.shootResidual (fun s => -2*m*(a^2*(1-s^2)^2-1)) t (S.u t) (S.du t)=0 := by
  have h := S.equation t ht
  have hu := S.positive t ht
  unfold OdaniCompact.shootResidual
  field_simp [hu.ne'] at h
  linear_combination h

/-- The scalar comparison identifies every positive normalized shoot
with the same initial turn on the whole half-orbit. -/
theorem NormalizedShoot.unique_speed {m a : ℝ} (S Q : NormalizedShoot m a) :
    EqOn S.u Q.u (Icc 0 1) := by
  let b : ℝ → ℝ := fun s => -2*m*(a^2*(1-s^2)^2-1)
  have cs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := (S.deriv t ht).continuousWithinAt
  have cq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := (Q.deriv t ht).continuousWithinAt
  have ds (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :=
    (S.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have dq (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :=
    (Q.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hs (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) := S.positive t (Ioo_subset_Icc_self ht)
  have hq (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) := Q.positive t (Ioo_subset_Icc_self ht)
  have hrs (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) := S.residual (Ioo_subset_Icc_self ht)
  have hrq (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) := Q.residual (Ioo_subset_Icc_self ht)
  have h0 : S.u 0 = Q.u 0 := S.initial_speed.trans Q.initial_speed.symm
  intro t ht
  exact le_antisymm
    (OdaniCompact.upper_barrier (b:=b) le_rfl le_rfl cs cq ds dq hs hq hrs
      (fun x hx => (hrq x hx).ge) h0.le t ht)
    (OdaniCompact.lower_barrier (b:=b) le_rfl le_rfl cs cq ds dq hs hq hrs
      (fun x hx => (hrq x hx).le) h0.ge t ht)

#print axioms exists_normalized_shoot
#print axioms NormalizedShoot.unique_speed

end

end VdPUnimodality
