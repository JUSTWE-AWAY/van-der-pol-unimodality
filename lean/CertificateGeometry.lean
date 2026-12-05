module

public import SecondResidual
public import TrianglePiece
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace OdaniUnimodal.Replay

open Set OdaniCompact OdaniUnimodal

noncomputable section

def timeTick (t : ℤ) : ℝ := (t:ℝ)/(T:ℝ)

def muTick (m : ℤ) : ℝ := (m:ℝ)/(M:ℝ)

def betaTick (b : ℤ) : ℝ := (b:ℝ)/(X:ℝ)

def valueTick (c : ℤ) : ℝ := (c:ℝ)/(Q:ℝ)

theorem timeTick_mono : Monotone timeTick :=
  fun _ _ h => div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num [T])

theorem muTick_mono : Monotone muTick :=
  fun _ _ h => div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num [M])

theorem betaTick_mono : Monotone betaTick :=
  fun _ _ h => div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num [X])

theorem valueTick_strictMono : StrictMono valueTick :=
  fun _ _ h => div_lt_div_of_pos_right (Int.cast_lt.mpr h) (by norm_num [Q])

@[simp] theorem timeTick_zero : timeTick 0 = 0 := by simp [timeTick]

@[simp] theorem timeTick_top : timeTick T = 1 := by norm_num [timeTick, T]

def coordinate (t h : ℤ) (s : ℝ) : ℝ := ((T:ℝ)*s-(t:ℝ))/(h:ℝ)

theorem coordinate_mem {t h : ℤ} (hh : 0 < h) {s : ℝ}
    (hs : s ∈ Icc (timeTick t) (timeTick (t+h))) : coordinate t h s ∈ Icc 0 1 := by
  have hT : 0 < (T:ℝ) := by norm_num [T]
  have hh' : 0 < (h:ℝ) := Int.cast_pos.mpr hh
  have hl : (t:ℝ) ≤ s*(T:ℝ) := (div_le_iff₀ hT).mp hs.1
  have hr : s*(T:ℝ) ≤ (t:ℝ)+(h:ℝ) := by
    simpa only [Int.cast_add] using (le_div_iff₀ hT).mp hs.2
  unfold coordinate
  exact ⟨div_nonneg (by linarith) hh'.le,(div_le_one₀ hh').mpr (by linarith)⟩

theorem localTime_coordinate {t h : ℤ} (hh : h ≠ 0) (s : ℝ) :
    localTime t h (coordinate t h s) = s := by
  unfold localTime coordinate
  field_simp [Int.cast_ne_zero.mpr hh, show (T:ℝ) ≠ 0 by norm_num [T]]
  ring

theorem coordinate_left (t h : ℤ) :
    coordinate t h (timeTick t) = 0 := by
  unfold coordinate timeTick
  rw [mul_div_cancel₀ _ (by norm_num [T] : (T:ℝ) ≠ 0)]
  simp

theorem coordinate_right {t h : ℤ} (hh : h ≠ 0) :
    coordinate t h (timeTick (t+h)) = 1 := by
  unfold coordinate timeTick
  rw [mul_div_cancel₀ _ (by norm_num [T] : (T:ℝ) ≠ 0), Int.cast_add, add_sub_cancel_left,
    div_self (Int.cast_ne_zero.mpr hh)]

theorem scaledValue_zero (p : Poly) : scaledValue p 0 = valueTick (p.headD 0) := by
  cases p <;> simp [scaledValue, valueTick, evalPoly]

theorem scaledValue_one (p : Poly) : scaledValue p 1 = valueTick p.sum := by
  have h : evalPoly p 1 = (p.sum:ℝ) := by
    induction p with
    | nil => simp [evalPoly]
    | cons a p ih => simp [evalPoly, ih]
  rw [scaledValue,h,valueTick]

theorem coordinate_deriv (t h : ℤ) (s : ℝ) :
    HasDerivAt (coordinate t h) ((T:ℝ)/(h:ℝ)) s := by
  unfold coordinate
  simpa only [id_eq, mul_one] using
    ((((hasDerivAt_id s).const_mul (T:ℝ)).sub_const (t:ℝ)).div_const (h:ℝ))

theorem scaledValue_coordinate_deriv (p : Poly) (t h : ℤ) (s : ℝ) :
    HasDerivAt (fun u => scaledValue p (coordinate t h u))
      (scaledDeriv p h (coordinate t h s)) s := by
  have hd := ((hasDerivAt_evalPoly p (coordinate t h s)).div_const (Q:ℝ)).scomp s
    (coordinate_deriv t h s)
  convert hd using 1
  · rfl
  · simp only [scaledDeriv, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
    ring

/-- A certificate polynomial as a function of normalized physical position. -/
def certificatePiece (p : Poly) (t h : ℤ) : Piece (timeTick t) (timeTick (t+h)) where
  val s := scaledValue p (coordinate t h s)
  dv s := scaledDeriv p h (coordinate t h s)
  cont := ((continuous_iff_continuousAt.mpr fun s =>
    (scaledValue_coordinate_deriv p t h s).continuousAt)).continuousOn
  deriv s _ := scaledValue_coordinate_deriv p t h s

theorem certificatePiece_left (p : Poly) (t h : ℤ) :
    (certificatePiece p t h).val (timeTick t) = valueTick (p.headD 0) := by
  change scaledValue p (coordinate t h (timeTick t)) = _
  rw [coordinate_left,scaledValue_zero]

theorem certificatePiece_right (p : Poly) {t h : ℤ} (hh : h ≠ 0) :
    (certificatePiece p t h).val (timeTick (t+h)) = valueTick p.sum := by
  change scaledValue p (coordinate t h (timeTick (t+h))) = _
  rw [coordinate_right hh,scaledValue_one]

def speedForcing (β μ σ : ℝ) (s : ℝ) : ℝ := μ * (σ*2*(β*(1-s^2)^2-1))

def firstForcing (β σ : ℝ) (s : ℝ) : ℝ := σ*2*(β*(1-s^2)^2-1)

theorem forceU_ticks (β σ : ℤ) (μ s : ℝ) :
    forceU β σ ((M:ℝ)*μ) s = speedForcing (betaTick β) μ σ s := by
  unfold forceU speedForcing betaTick
  field_simp [show (M:ℝ) ≠ 0 from by norm_num [M]]

theorem firstForcing_eq (β σ : ℤ) (s : ℝ) :
    forceR β σ s = firstForcing (betaTick β) σ s := rfl

theorem firstForcing_mono {β γ σ : ℝ} (h : 0 ≤ σ*(γ-β)) (s : ℝ) :
    firstForcing β σ s ≤ firstForcing γ σ s := by
  apply sub_nonneg.mp
  unfold firstForcing
  have h' := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h) (sq_nonneg (1-s^2))
  nlinarith only [h']

theorem signed_force_residual {p dp s β γ μ σ w : ℝ} (ht : 0 ≤ s) (hp : 0 ≤ p) (hm : 0 ≤ μ)
    (hb : 0 ≤ (w*σ)*(γ-β))
    (h : 0 ≤ w * shootResidual (speedForcing γ μ σ) s p dp) :
    0 ≤ w * shootResidual (speedForcing β μ σ) s p dp := by
  have he : w*shootResidual (speedForcing β μ σ) s p dp =
      w*shootResidual (speedForcing γ μ σ) s p dp +
        (s*p*μ*2*(1-s^2)^2)*((w*σ)*(γ-β)) := by
    unfold speedForcing shootResidual
    ring
  rw [he]
  exact add_nonneg h (mul_nonneg (by positivity) hb)

theorem piece_speed_sign {t h bl ml mh σ w : ℤ} {p : Poly} {μ β : ℝ}
    (hh : 0 < h) (ht : 0 ≤ t) (hlen : p.length ≤ 9)
    (hμ : μ ∈ Icc (muTick ml) (muTick mh)) (hμ0 : 0 ≤ μ)
    (hβ : 0 ≤ ((w:ℝ)*(σ:ℝ))*(betaTick bl-β))
    (hcheck : uCheck (space t h) h bl σ w ml mh p = true) :
    ∀ s ∈ Icc (timeTick t) (timeTick (t+h)),
      0 < (certificatePiece p t h).val s ∧
      0 ≤ (w:ℝ)*shootResidual (speedForcing β μ σ) s
        ((certificatePiece p t h).val s) ((certificatePiece p t h).dv s) := by
  have hm : 0 < (M:ℝ) := by norm_num [M]
  have hml : (ml:ℝ) ≤ (M:ℝ)*μ := by
    simpa only [mul_comm] using (div_le_iff₀ hm).mp hμ.1
  have hmh : (M:ℝ)*μ ≤ (mh:ℝ) := by
    simpa only [mul_comm] using (le_div_iff₀ hm).mp hμ.2
  intro s hs
  have hx := coordinate_mem hh hs
  have h := speed_residual_sound hh hlen hx.1 hx.2 hml hmh hcheck
  rw [localTime_coordinate hh.ne',funext (forceU_ticks bl σ μ)] at h
  exact ⟨h.1, signed_force_residual ((timeTick_zero ▸ timeTick_mono ht).trans hs.1)
    h.1.le hμ0 hβ h.2⟩

#print axioms coordinate_mem
#print axioms scaledValue_coordinate_deriv
#print axioms piece_speed_sign

end

end OdaniUnimodal.Replay
