import TurnInitialization
import CertificateBarriers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option Elab.async false

namespace VdPUnimodality

open Filter Set OdaniUnimodal.Replay
open scoped Topology ContDiff

noncomputable section

structure DampingRow (β σ : ℝ) where
  u : Coordinates → ℝ
  smooth : ∀ (t : ℝ), t ∈ Icc (0:ℝ) 1 → ∀ μ : ℝ, ContDiffAt ℝ 4 u (t,μ)
  positive : ∀ t ∈ Icc (0:ℝ) 1, ∀ μ, 0 < u (t,μ)
  turn : ∀ μ, u (0,μ) = Real.sqrt 2
  equation : ∀ t ∈ Ioo (0:ℝ) 1, ∀ μ,
    dtime u (t,μ) = shootDrift t (u (t,μ)) + μ*firstForcing β σ t

private def divided (f : ℝ → ℝ) (n : ℕ) (atZero : ℝ) (t : ℝ) : ℝ :=
  if t=0 then atZero else f t/t^n

private theorem divided_continuous {f : ℝ → ℝ} {n : ℕ} {atZero : ℝ}
    (hf : ContinuousOn f (Icc 0 1))
    (hlim : Tendsto (fun t => f t/t^n) (𝓝[>] (0:ℝ)) (𝓝 atZero)) :
    ContinuousOn (divided f n atZero) (Icc 0 1) := by
  intro t ht
  by_cases h : t=0
  · subst t
    have hs : ContinuousWithinAt (divided f n atZero) (Ioi 0) 0 := by
      unfold ContinuousWithinAt
      rw [show divided f n atZero 0=atZero by simp [divided]]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
      have hpos : 0 < t := ht
      simp [divided,hpos.ne']
    have hset : insert (0:ℝ) (Ioi 0) = Ici 0 := by
      ext t
      simp only [mem_insert_iff,mem_Ioi,mem_Ici]
      constructor
      · rintro (rfl | hh)
        · exact le_rfl
        · exact hh.le
      · intro h
        exact (lt_or_eq_of_le h).elim Or.inr (fun he => Or.inl he.symm)
    have hci := hs.insert
    rw [hset] at hci
    exact hci.mono fun _ ht => ht.1
  · have hq := (hf t ht).div (continuousAt_id.pow n).continuousWithinAt (pow_ne_zero _ h)
    apply hq.congr_of_eventuallyEq
    · filter_upwards [(eventually_gt_nhds (lt_of_le_of_ne ht.1 (Ne.symm h))).filter_mono nhdsWithin_le_nhds]
        with s hs
      simp [divided,hs.ne']
    · simp [divided,h]

private theorem divided_derivative {f : ℝ → ℝ} {n : ℕ} {atZero t f' : ℝ} (ht : 0 < t)
    (hd : HasDerivAt (fun s => f s/s^n) f' t) : HasDerivAt (divided f n atZero) f' t := by
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  simp [divided,hs.ne']

private def pieceOfDifferentiable (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ f t) : OdaniUnimodal.Piece 0 1 where
  val := f
  dv := deriv f
  cont := hc
  deriv t ht := (hd t ht).hasDerivAt

private theorem time_smooth {f : Coordinates → ℝ} {t μ : ℝ} {n : ℕ∞ω}
    (h : ContDiffAt ℝ n f (t,μ)) : ContDiffAt ℝ n (fun s => f (s,μ)) t := by
  exact h.comp t (contDiffAt_id.prodMk contDiffAt_const)

theorem DampingRow.smoothShoot {β σ : ℝ} (D : DampingRow β σ) :
    SmoothShoot D.u ((Ioo 0 1) ×ˢ (univ : Set ℝ)) (firstForcing β σ) where
  isOpen_region := isOpen_Ioo.prod isOpen_univ
  smooth p hp := (D.smooth p.1 (Ioo_subset_Icc_self hp.1) p.2).contDiffWithinAt
  time_ne _ hp := (show _ ∈ Ioo (0:ℝ) 1 from hp.1).1.ne'
  speed_ne p hp := (D.positive p.1 (Ioo_subset_Icc_self hp.1) p.2).ne'
  equation p hp := D.equation p.1 hp.1 p.2

private theorem DampingRow.firstZero {β σ : ℝ} (D : DampingRow β σ) (μ : ℝ) :
    dparameter D.u (0,μ)=0 := by
  have hp := parameter_hasDerivAt ((D.smooth 0 (by norm_num) μ).differentiableAt (by norm_num))
  rw [show (fun s => D.u (0,s)) = (fun _ : ℝ => Real.sqrt 2) from funext D.turn] at hp
  exact hp.unique (hasDerivAt_const μ (Real.sqrt 2))

private theorem DampingRow.secondZero {β σ : ℝ} (D : DampingRow β σ) (μ : ℝ) :
    dparameter (dparameter D.u) (0,μ)=0 := by
  have hs : ContDiffAt ℝ 3 (dparameter D.u) (0,μ) :=
    dparameter_contDiffAt (D.smooth 0 (by norm_num) μ)
  have hp := parameter_hasDerivAt (hs.differentiableAt (by norm_num))
  rw [show (fun s => dparameter D.u (0,s)) = (fun _ : ℝ => 0) from funext D.firstZero] at hp
  exact hp.unique (hasDerivAt_const μ (0:ℝ))

/-- The compact checker may use the genuine first two partial derivatives
of the shoot, extended continuously at zero in the normalized time. -/
def DampingRow.profile {β σ : ℝ} (D : DampingRow β σ) (μ : ℝ) :
    VariationProfile β μ σ := by
  let u := fun t => D.u (t,μ)
  let p := fun t => dparameter D.u (t,μ)
  let z := fun t => dparameter (dparameter D.u) (t,μ)
  let force := firstForcing β σ
  let r0 := force 0/3
  let s0 := r0^2/(2*Real.sqrt 2)
  have hU (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 4 D.u (t,μ) := D.smooth t ht μ
  have hP (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 3 (dparameter D.u) (t,μ) :=
    dparameter_contDiffAt (hU t ht)
  have hZ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ContDiffAt ℝ 2 (dparameter (dparameter D.u)) (t,μ) := dparameter_contDiffAt (hP t ht)
  have hcu : ContinuousOn u (Icc 0 1) := fun t ht =>
    (time_smooth (hU t ht)).continuousAt.continuousWithinAt
  have hcp : ContinuousOn p (Icc 0 1) := fun t ht =>
    (time_smooth (hP t ht)).continuousAt.continuousWithinAt
  have hcz : ContinuousOn z (Icc 0 1) := fun t ht =>
    (time_smooth (hZ t ht)).continuousAt.continuousWithinAt
  have hu0 : u 0 = Real.sqrt 2 := D.turn μ
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hu00 : u 0 ≠ 0 := hu0 ▸ hsqrt.ne'
  have hUf : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt u (dtime D.u (t,μ)) t := by
    intro t ht
    exact time_hasDerivAt ((hU t (Ioo_subset_Icc_self ht)).differentiableAt (by norm_num))
  have hpf : ∀ t ∈ Ioo (0:ℝ) 1,
      HasDerivAt p (drift_u t (u t)*p t+force t) t := by
    intro t ht
    rw [← D.smoothShoot.firstVariation (show (t,μ) ∈ Ioo (0:ℝ) 1 ×ˢ (univ : Set ℝ) from ⟨ht,trivial⟩)]
    exact time_hasDerivAt ((hP t (Ioo_subset_Icc_self ht)).differentiableAt (by norm_num))
  have hzf : ∀ t ∈ Ioo (0:ℝ) 1,
      HasDerivAt z (drift_u t (u t)*z t+drift_uu t (u t)*(p t)^2) t := by
    intro t ht
    rw [← D.smoothShoot.secondVariation (show (t,μ) ∈ Ioo (0:ℝ) 1 ×ˢ (univ : Set ℝ) from ⟨ht,trivial⟩)]
    exact time_hasDerivAt ((hZ t (Ioo_subset_Icc_self ht)).differentiableAt (by norm_num))
  have htime : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 := by
    have hlt := (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),hlt] with t ht hlt'
    exact ⟨ht,hlt'⟩
  have huc := (time_smooth (hU 0 (by norm_num))).continuousAt
  have hp1 := (time_smooth (hP 0 (by norm_num))).of_le (show (1:ℕ∞ω) ≤ 3 by norm_num)
  have hz2 := time_smooth (hZ 0 (by norm_num))
  have hf : ContinuousAt force 0 := by unfold force firstForcing; fun_prop
  have hpLim : Tendsto (fun t => p t/t) (𝓝[>] (0:ℝ)) (𝓝 r0) := by
    apply first_variation_turn huc hu0 hp1 (D.firstZero μ) hf
    filter_upwards [htime] with t ht
    rw [(hpf t ht).deriv]
    unfold drift_u
    ring
  let B := fun t : ℝ => 1+2*(1-t^2)/(u t)^2
  let C := fun t : ℝ => 4*(1-t^2)/(u t)^3
  have hB : ContinuousAt B 0 := by
    apply continuousAt_const.add
    apply (((continuousAt_const.sub (continuousAt_id.pow 2)).const_mul 2).div (huc.pow 2))
    exact pow_ne_zero _ hu00
  have hC : ContinuousAt C 0 :=
    (((continuousAt_const.sub (continuousAt_id.pow 2)).const_mul 4).div (huc.pow 3))
      (pow_ne_zero _ hu00)
  have hB0 : B 0=2 := by
    have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    norm_num [B,hu0,hs]
  have hCL : C 0*r0^2/4=s0 := by
    have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    have hs3 : (Real.sqrt 2)^3 = 2*Real.sqrt 2 := by
      calc
        (Real.sqrt 2)^3 = (Real.sqrt 2)^2*Real.sqrt 2 := pow_succ _ _
        _ = _ := by rw [hs]
    unfold C s0
    rw [hu0,hs3]
    norm_num
    ring
  have hzLim : Tendsto (fun t => z t/t^2) (𝓝[>] (0:ℝ)) (𝓝 s0) := by
    rw [← hCL]
    apply second_variation_turn hz2 (D.secondZero μ) hB hB0 hC hpLim
    filter_upwards [htime] with t ht
    have hu := D.positive t (Ioo_subset_Icc_self ht) μ
    rw [(hzf t ht).deriv]
    unfold drift_u drift_uu B C
    field_simp [ht.1.ne']
    ring
  let rr := divided p 1 r0
  let ss := divided z 2 s0
  have hR (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt rr ((force t-(2+2*(1-t^2)/(u t)^2)*rr t)/t) t := by
    have h := regularized_first_variation ht.1.ne' (D.positive t (Ioo_subset_Icc_self ht) μ).ne'
      (hpf t ht)
    apply divided_derivative ht.1
    simpa only [pow_one,rr,divided,ite_eq_right ht.1.ne'] using h
  have hS (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt ss ((4*(1-t^2)*(rr t)^2/(u t)^3-(3+2*(1-t^2)/(u t)^2)*ss t)/t) t := by
    have h := regularized_second_variation ht.1.ne'
      (D.positive t (Ioo_subset_Icc_self ht) μ).ne' (hzf t ht)
    apply divided_derivative ht.1
    simpa only [rr,ss,divided,ite_eq_right ht.1.ne',pow_one] using h
  let up := pieceOfDifferentiable u hcu fun t ht => (hUf t ht).differentiableAt
  let rp := pieceOfDifferentiable rr (divided_continuous hcp (by simpa only [pow_one] using hpLim))
    fun t ht => (hR t ht).differentiableAt
  let sp := pieceOfDifferentiable ss (divided_continuous hcz hzLim)
    fun t ht => (hS t ht).differentiableAt
  refine ⟨⟨up,?_,?_,hu0⟩,rp,sp,?_,?_,?_,?_⟩
  · exact fun t ht => D.positive t (Ioo_subset_Icc_self ht) μ
  · intro t ht
    have hu := D.positive t (Ioo_subset_Icc_self ht) μ
    change OdaniCompact.shootResidual (speedForcing β μ σ) t (u t) (deriv u t)=0
    rw [(hUf t ht).deriv,D.equation t ht μ]
    unfold OdaniCompact.shootResidual shootDrift speedForcing firstForcing
    field_simp [hu.ne',ht.1.ne']
    ring
  · intro t ht
    change OdaniUnimodal.firstResidual t (u t) (force t) (rr t) (deriv rr t)=0
    rw [(hR t ht).deriv]
    exact firstResidual_of_regularized ht.1.ne' (D.positive t (Ioo_subset_Icc_self ht) μ).ne'
  · intro t ht
    change OdaniUnimodal.secondResidual t (u t) (rr t) (ss t) (deriv ss t)=0
    rw [(hS t ht).deriv]
    exact secondResidual_of_regularized ht.1.ne' (D.positive t (Ioo_subset_Icc_self ht) μ).ne'
  · change rr 0=r0
    simp [rr,divided]
  · change ss 0=(rr 0)^2/(2*Real.sqrt 2)
    simp [ss,rr,divided,s0]

theorem DampingRow.profile_speed {β σ : ℝ} (D : DampingRow β σ) (μ t : ℝ) :
    (D.profile μ).u.val t = D.u (t,μ) := rfl

theorem DampingRow.profile_first {β σ : ℝ} (D : DampingRow β σ) (μ : ℝ) :
    (D.profile μ).r.val 1 = dparameter D.u (1,μ) := by
  change divided (fun t => dparameter D.u (t,μ)) 1 _ 1 = _
  simp [divided]

theorem DampingRow.profile_second {β σ : ℝ} (D : DampingRow β σ) (μ : ℝ) :
    (D.profile μ).s.val 1 = dparameter (dparameter D.u) (1,μ) := by
  change divided (fun t => dparameter (dparameter D.u) (t,μ)) 2 _ 1 = _
  simp [divided]

#print axioms DampingRow.profile
#print axioms DampingRow.profile_first
#print axioms DampingRow.profile_second

end

end VdPUnimodality
