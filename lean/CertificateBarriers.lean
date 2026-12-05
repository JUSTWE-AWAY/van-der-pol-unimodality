module

public import CertificateGeometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace OdaniUnimodal.Replay

open Set OdaniCompact OdaniUnimodal

noncomputable section

structure SpeedProfile (β μ σ : ℝ) where
  u : Piece 0 1
  positive : ∀ t ∈ Ioo (0:ℝ) 1, 0 < u.val t
  equation : ∀ t ∈ Ioo (0:ℝ) 1, shootResidual (speedForcing β μ σ) t (u.val t) (u.dv t) = 0
  initial : u.val 0 = Real.sqrt 2

structure VariationProfile (β μ σ : ℝ) extends SpeedProfile β μ σ where
  r : Piece 0 1
  s : Piece 0 1
  firstEquation : ∀ t ∈ Ioo (0:ℝ) 1,
    firstResidual t (u.val t) (firstForcing β σ t) (r.val t) (r.dv t) = 0
  secondEquation : ∀ t ∈ Ioo (0:ℝ) 1,
    secondResidual t (u.val t) (r.val t) (s.val t) (s.dv t) = 0
  firstInitial : r.val 0 = firstForcing β σ 0/3
  secondInitial : s.val 0 = (r.val 0)^2/(2*Real.sqrt 2)

structure CellProfiles (m : Cell) (σ : ℤ) (β μ : ℝ) where
  main : VariationProfile β μ σ
  lowerMidpoint : SpeedProfile (betaTick m.betaLo) (muTick (midpoint m)) σ
  upperMidpoint : SpeedProfile (betaTick m.betaHi) (muTick (midpoint m)) σ

structure CellBounds {m : Cell} {σ : ℤ} {β μ : ℝ} (S : CellProfiles m σ β μ)
    (t : ℝ) (a : ℕ → ℝ) : Prop where
  speedLower : a 0 ≤ S.main.u.val t
  speedUpper : S.main.u.val t ≤ a 1
  lowerAmplitude : 0 ≤ (σ:ℝ)*(a 2-S.lowerMidpoint.u.val t)
  upperAmplitude : 0 ≤ -(σ:ℝ)*(a 3-S.upperMidpoint.u.val t)
  firstLower : a 4 ≤ S.main.r.val t
  firstUpper : S.main.r.val t ≤ a 5
  secondOneSided : m.mode = 1 → 0 ≤ -(σ:ℝ)*(a 6-S.main.s.val t)

def restrictPiece (p : Piece 0 1) {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) : Piece l r where
  val := p.val
  dv := p.dv
  cont := p.cont.mono fun _ ht => ⟨hl.trans ht.1, ht.2.trans hr⟩
  deriv t ht := p.deriv t ⟨hl.trans_lt ht.1, ht.2.trans_le hr⟩

theorem midpoint_between {m : Cell} (hm : m.lo ≤ m.hi) : m.lo ≤ midpoint m ∧ midpoint m ≤ m.hi := by
  unfold midpoint
  omega

theorem adverse_bound {m : Cell} {σ w : ℤ} {β : ℝ}
    (hβ : β ∈ Icc (betaTick m.betaLo) (betaTick m.betaHi)) :
    0 ≤ ((w:ℝ)*(σ:ℝ))*(betaTick (adverse m σ w)-β) := by
  unfold adverse
  split
  · rename_i hs
    have hc : 0 ≤ (w:ℝ)*(σ:ℝ) := by exact_mod_cast (mul_comm σ w ▸ hs.le)
    exact mul_nonneg hc (sub_nonneg.mpr hβ.2)
  · rename_i hs
    have hc : (w:ℝ)*(σ:ℝ) ≤ 0 := by
      exact_mod_cast (mul_comm σ w ▸ le_of_not_gt hs)
    exact mul_nonneg_of_nonpos_of_nonpos hc (sub_nonpos.mpr hβ.1)

private theorem lower_adverse (m : Cell) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    adverse m σ (-1) = if σ=1 then m.betaLo else m.betaHi := by
  rcases hσ with rfl | rfl <;> norm_num [adverse]

private theorem upper_adverse (m : Cell) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    adverse m σ 1 = if σ=1 then m.betaHi else m.betaLo := by
  rcases hσ with rfl | rfl <;> norm_num [adverse]

theorem curve_length_le {ps : List Poly} (hp : ps.all (fun p => decide (p.length=9)) = true)
    (i : ℕ) : (curve ps i).length ≤ 9 := by
  unfold curve
  cases h : ps[i]? with
  | none => simp
  | some p =>
    have he := of_decide_eq_true (List.all_eq_true.mp hp p (List.mem_of_getElem? h))
    simpa using he.le

private theorem speed_comparison {β μ σ w : ℝ} {l r : ℝ}
    (S : SpeedProfile β μ σ) (p : Piece l r)
    (hw : w = 1 ∨ w = -1) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hsign : ∀ s ∈ Icc l r,
      0 < p.val s ∧ 0 ≤ w*shootResidual (speedForcing β μ σ) s (p.val s) (p.dv s))
    (hstart : 0 ≤ w*(p.val l-S.u.val l)) :
    ∀ s ∈ Icc l r, 0 ≤ w*(p.val s-S.u.val s) := by
  let u := restrictPiece S.u hl hr
  have hmem (s : ℝ) (hs : s ∈ Ioo l r) : s ∈ Ioo (0:ℝ) 1 :=
    ⟨hl.trans_lt hs.1,hs.2.trans_le hr⟩
  have hu (s : ℝ) (hs : s ∈ Ioo l r) : 0 < u.val s := S.positive s (hmem s hs)
  have he (s : ℝ) (hs : s ∈ Ioo l r) :
      shootResidual (speedForcing β μ σ) s (u.val s) (u.dv s) = 0 := S.equation s (hmem s hs)
  have hp (s : ℝ) (hs : s ∈ Ioo l r) := (hsign s (Ioo_subset_Icc_self hs)).1
  rcases hw with rfl | rfl
  · simp only [one_mul, sub_nonneg] at hstart ⊢
    apply upper_barrier hl hr u.cont p.cont u.deriv p.deriv hu hp he _ hstart
    intro s hs
    simpa only [one_mul] using (hsign s (Ioo_subset_Icc_self hs)).2
  · simp only [neg_one_mul, neg_nonneg, sub_nonpos] at hstart ⊢
    apply lower_barrier hl hr u.cont p.cont u.deriv p.deriv hu hp he _ hstart
    intro s hs
    simpa only [neg_one_mul, neg_nonneg] using (hsign s (Ioo_subset_Icc_self hs)).2

/-- The Boolean checks on a single time piece propagate all bounds to its
right endpoint and every time in between. -/
theorem certificatePiece_sound {m : Cell} {σ t h : ℤ} {β μ : ℝ} {ps : List Poly}
    (S : CellProfiles m σ β μ) (hmeta : validMeta m = true)
    (hβ : β ∈ Icc (betaTick m.betaLo) (betaTick m.betaHi))
    (hμ : μ ∈ Icc (muTick m.lo) (muTick m.hi))
    (ht : 0 ≤ t) (hh : 0 < h) (hend : t+h ≤ T)
    (hp : checkPiece m σ t h ps = true)
    (hstart : CellBounds S (timeTick t) (fun i => (certificatePiece (curve ps i) t h).val (timeTick t))) :
    ∀ s ∈ Icc (timeTick t) (timeTick (t+h)),
      CellBounds S s (fun i => (certificatePiece (curve ps i) t h).val s) := by
  let l := timeTick t
  let r := timeTick (t+h)
  let p := fun i => certificatePiece (curve ps i) t h
  have hl : 0 ≤ l := timeTick_zero ▸ timeTick_mono ht
  have hr : r ≤ 1 := timeTick_top ▸ timeTick_mono hend
  have hm : 0 < m.lo ∧ m.lo < m.hi ∧ 3*X < m.betaLo ∧ m.betaLo < m.betaHi ∧ m.mode ≤ 2 :=
    of_decide_eq_true hmeta
  have hm0 : (0:ℝ) ≤ (m.lo:ℝ) := by exact_mod_cast hm.1.le
  have hμ0 : (0:ℝ) ≤ μ := (div_nonneg hm0 (by norm_num [M])).trans hμ.1
  have hmc := midpoint_between hm.2.1.le
  have hμm : (0:ℝ) ≤ muTick (midpoint m) :=
    div_nonneg (by exact_mod_cast hm.1.le.trans hmc.1) (by norm_num [M])
  have hμmc : muTick (midpoint m) ∈ Icc (muTick (midpoint m)) (muTick (midpoint m)) := ⟨le_rfl,le_rfl⟩
  simp only [checkPiece, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hp
  rcases hp with ⟨hlen, hσ, hpolys, huL, huH, hmidL, hmidH, hrL, hrH, hs⟩
  rw [← lower_adverse m hσ] at huL
  rw [← upper_adverse m hσ] at huH
  have hsr : (σ:ℝ) = 1 ∨ (σ:ℝ) = -1 := by
    rcases hσ with he | he <;> simp [he]
  have hul := piece_speed_sign hh ht (curve_length_le hpolys 0) hμ hμ0
    (adverse_bound (w:= -1) hβ) huL
  have huh := piece_speed_sign hh ht (curve_length_le hpolys 1) hμ hμ0
    (adverse_bound (w:=1) hβ) huH
  have huml := piece_speed_sign (β:=betaTick m.betaLo)
    hh ht (curve_length_le hpolys 2) hμmc hμm (by simp) hmidL
  have humh := piece_speed_sign (β:=betaTick m.betaHi)
    hh ht (curve_length_le hpolys 3) hμmc hμm (by simp) hmidH
  have hml := speed_comparison S.lowerMidpoint (p 2) hsr hl hr huml hstart.lowerAmplitude
  have hneg : -(σ:ℝ) = 1 ∨ -(σ:ℝ) = -1 := by rcases hsr with h | h <;> simp [h]
  have hmh := speed_comparison S.upperMidpoint (p 3) hneg hl hr
    (by simpa only [Int.cast_neg] using humh) hstart.upperAmplitude
  let u := restrictPiece S.main.u hl hr
  let f := restrictPiece S.main.r hl hr
  let g := restrictPiece S.main.s hl hr
  let lo := firstForcing (betaTick (adverse m σ (-1))) σ
  let hi := firstForcing (betaTick (adverse m σ 1)) σ
  have hmem (s : ℝ) (hm : s ∈ Ioo l r) : s ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_lt hm.1,hm.2.trans_le hr⟩
  have hpos (s : ℝ) (hs : s ∈ Ioo l r) : 0 < u.val s := S.main.positive s (hmem s hs)
  have hforce (s : ℝ) : lo s ≤ firstForcing β σ s ∧ firstForcing β σ s ≤ hi s := by
    constructor
    · apply firstForcing_mono _ s
      convert adverse_bound (σ:=σ) (w:= -1) hβ using 1
      push_cast
      ring
    · have h := adverse_bound (σ:=σ) (w:=1) hβ
      simp only [Int.cast_one, one_mul] at h
      exact firstForcing_mono h s
  have hR (s : ℝ) (hsi : s ∈ Ioo l r) :=
    coordinate_mem hh (Ioo_subset_Icc_self hsi)
  have hsL (s : ℝ) (hsi : s ∈ Ioo l r) := by
    have hq := first_residual_signed_sound hh (hR s hsi).1 (hR s hsi).2 hrL
    simp only [localTime_coordinate hh.ne', firstForcing_eq, Int.cast_neg, Int.cast_one,
      neg_one_mul, neg_nonneg] at hq
    exact hq
  have hsH (s : ℝ) (hsi : s ∈ Ioo l r) := by
    have hq := first_residual_signed_sound hh (hR s hsi).1 (hR s hsi).2 hrH
    simp only [localTime_coordinate hh.ne', firstForcing_eq, Int.cast_one, one_mul] at hq
    exact hq
  have hur := triangle_ur_piece u f (p 0) (p 1) (p 4) (p 5) hl hr hpos
    (fun s hsi => (hul s (Ioo_subset_Icc_self hsi)).1)
    (fun s hsi => (huh s (Ioo_subset_Icc_self hsi)).1)
    (fun s hsi => S.main.equation s (hmem s hsi))
    (fun s hsi => by simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_nonneg] using
      (hul s (Ioo_subset_Icc_self hsi)).2)
    (fun s hsi => by simpa only [Int.cast_one, one_mul] using (huh s (Ioo_subset_Icc_self hsi)).2)
    (fun s hsi => S.main.firstEquation s (hmem s hsi))
    (fun s _ => hforce s)
    (fun s hsi => hsL s hsi _ (by simp))
    (fun s hsi => hsL s hsi _ (by simp))
    (fun s hsi => hsH s hsi _ (by simp))
    (fun s hsi => hsH s hsi _ (by simp))
    ⟨hstart.speedLower,hstart.speedUpper,hstart.firstLower,hstart.firstUpper⟩
  intro s hsi
  obtain ⟨hlU, hhU, hlR, hhR⟩ := hur s hsi
  refine ⟨hlU,hhU,hml s hsi,hmh s hsi,hlR,hhR,?_⟩
  intro hm1
  rw [ite_eq_left hm1] at hs
  have htensor (z : ℝ) (hz : z ∈ Ioo l r) (k : Fin 4) (j : Fin 3) := by
    have hq := second_controls_signed_sound hh (hR z hz).1 (hR z hz).2
      (curve_length_le hpolys 4) (curve_length_le hpolys 5) hs k j
    rw [localTime_coordinate hh.ne', Int.cast_neg] at hq
    exact hq
  rcases hneg with hn | hn
  · simp only [hn, one_mul, sub_nonneg]
    apply triangle_s_upper_piece u f g (p 0) (p 1) (p 4) (p 5) (p 6)
      hl hr hpos hur (fun z hz => S.main.secondEquation z (hmem z hz)) _ _ s hsi
    · intro z hz k j
      have h := htensor z hz k j
      rw [hn, one_mul] at h
      exact sub_nonneg.mp h
    · have h := hstart.secondOneSided hm1
      rw [hn, one_mul, sub_nonneg] at h
      exact h
  · simp only [hn, neg_one_mul, neg_nonneg, sub_nonpos]
    apply triangle_s_lower_piece u f g (p 0) (p 1) (p 4) (p 5) (p 6)
      hl hr hpos hur (fun z hz => S.main.secondEquation z (hmem z hz)) _ _ s hsi
    · intro z hz k j
      have h := htensor z hz k j
      rw [hn, neg_one_mul, neg_nonneg] at h
      exact sub_nonpos.mp h
    · have h := hstart.secondOneSided hm1
      rw [hn, neg_one_mul, neg_nonneg, sub_nonpos] at h
      exact h

#print axioms certificatePiece_sound

end

end OdaniUnimodal.Replay
