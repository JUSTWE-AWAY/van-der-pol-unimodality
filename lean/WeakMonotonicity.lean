module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Cancellation-free weak-end monotonicity from a signed third derivative.
All regularity assumptions are explicit; no numerical ODE is trusted here. -/

@[expose] public section
noncomputable section

namespace UnimodalityWeak

open Set

/-- Three derivative identities on the open positive interval, and the
closed-end continuity needed to include zero and the upper endpoint. -/
structure Jet3 (m : ℝ) (f f₁ f₂ f₃ : ℝ → ℝ) : Prop where
  cont0 : ContinuousOn f (Icc 0 m)
  cont1 : ContinuousOn f₁ (Icc 0 m)
  cont2 : ContinuousOn f₂ (Icc 0 m)
  deriv0 : ∀ t ∈ Ioo (0 : ℝ) m, HasDerivAt f (f₁ t) t
  deriv1 : ∀ t ∈ Ioo (0 : ℝ) m, HasDerivAt f₁ (f₂ t) t
  deriv2 : ∀ t ∈ Ioo (0 : ℝ) m, HasDerivAt f₂ (f₃ t) t

theorem derivative_bound_from_zero {m : ℝ} {f f' H H' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 m)) (hH : ContinuousOn H (Icc 0 m))
    (hfd : ∀ t ∈ Ioo (0 : ℝ) m, HasDerivAt f (f' t) t)
    (hHd : ∀ t ∈ Ioo (0 : ℝ) m, HasDerivAt H (H' t) t)
    (horder : ∀ t ∈ Ioo (0 : ℝ) m, f' t ≤ H' t) :
    ∀ x ∈ Icc (0 : ℝ) m, f x - f 0 ≤ H x - H 0 := by
  have hmono : MonotoneOn (fun t => H t - f t) (Icc 0 m) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => H' t - f' t)
      (convex_Icc 0 m) (hH.sub hf)
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hHd t ht).sub (hfd t ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact sub_nonneg.mpr (horder t ht)
  intro x hx
  have h0 : (0 : ℝ) ∈ Icc 0 m := ⟨le_rfl, hx.1.trans hx.2⟩
  have h := hmono h0 hx hx.1
  linarith

theorem linear_derivative (C x : ℝ) : HasDerivAt (fun t : ℝ => C * t) C x := by
  simpa using (hasDerivAt_id x).const_mul C

theorem quadratic_derivative (C x : ℝ) :
    HasDerivAt (fun t : ℝ => C * t ^ 2 / 2) (C * x) x := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  convert (hpow.const_mul C).div_const (2 : ℝ) using 1
  ring

theorem cubic6_derivative (C x : ℝ) :
    HasDerivAt (fun t : ℝ => C * t ^ 3 / 6) (C * x ^ 2 / 2) x := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  convert (hpow.const_mul C).div_const (6 : ℝ) using 1
  ring

theorem cubic3_derivative (C x : ℝ) :
    HasDerivAt (fun t : ℝ => C * t ^ 3 / 3) (C * x ^ 2) x := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  convert (hpow.const_mul C).div_const (3 : ℝ) using 1
  ring

/-- If f''(0)=0 and f'''≤C, then f''(x)≤Cx on the whole closed interval. -/
theorem second_le_linear {m C : ℝ} {f f₁ f₂ f₃ : ℝ → ℝ}
    (h : Jet3 m f f₁ f₂ f₃) (h₂₀ : f₂ 0 = 0)
    (h3 : ∀ t ∈ Ioo (0 : ℝ) m, f₃ t ≤ C) :
    ∀ x ∈ Icc (0 : ℝ) m, f₂ x ≤ C * x := by
  have hlin : ContinuousOn (fun t : ℝ => C * t) (Icc 0 m) := by fun_prop
  have hall := derivative_bound_from_zero h.cont2 hlin h.deriv2 (fun t _ => linear_derivative C t) h3
  intro x hx
  simpa [h₂₀] using hall x hx

/-- The signed third derivative gives a cubic upper Taylor envelope without
assuming a convergent Taylor expansion. -/
theorem cubicTaylor_upper {m C : ℝ} {f f₁ f₂ f₃ : ℝ → ℝ}
    (h : Jet3 m f f₁ f₂ f₃) (h₂₀ : f₂ 0 = 0)
    (h3 : ∀ t ∈ Ioo (0 : ℝ) m, f₃ t ≤ C) :
    ∀ x ∈ Icc (0 : ℝ) m, f x ≤ f 0 + f₁ 0 * x + C * x ^ 3 / 6 := by
  have hsecond := second_le_linear h h₂₀ h3
  have hquad : ContinuousOn (fun t : ℝ => C * t ^ 2 / 2) (Icc 0 m) := by fun_prop
  have hfirst_diff := derivative_bound_from_zero h.cont1 hquad h.deriv1
    (fun t _ => quadratic_derivative C t) (fun t ht => hsecond t ⟨ht.1.le, ht.2.le⟩)
  have hfirst : ∀ x ∈ Icc (0 : ℝ) m, f₁ x ≤ f₁ 0 + C * x ^ 2 / 2 := by
    intro x hx
    have hx' := hfirst_diff x hx
    norm_num at hx'
    linarith
  have hcubic : ContinuousOn (fun t : ℝ => f₁ 0 * t + C * t ^ 3 / 6) (Icc 0 m) := by fun_prop
  have hcd : ∀ t ∈ Ioo (0 : ℝ) m,
      HasDerivAt (fun x : ℝ => f₁ 0 * x + C * x ^ 3 / 6) (f₁ 0 + C * t ^ 2 / 2) t := by
    intro t _
    exact (linear_derivative (f₁ 0) t).add (cubic6_derivative C t)
  have hval := derivative_bound_from_zero h.cont0 hcubic h.deriv0 hcd
    (fun t ht => hfirst t ⟨ht.1.le, ht.2.le⟩)
  intro x hx
  have hx' := hval x hx
  norm_num at hx'
  linarith

theorem cubicTaylor_lower {m L : ℝ} {f f₁ f₂ f₃ : ℝ → ℝ}
    (h : Jet3 m f f₁ f₂ f₃) (h₂₀ : f₂ 0 = 0)
    (h3 : ∀ t ∈ Ioo (0 : ℝ) m, L ≤ f₃ t) :
    ∀ x ∈ Icc (0 : ℝ) m, f 0 + f₁ 0 * x + L * x ^ 3 / 6 ≤ f x := by
  have hneg : Jet3 m (fun x => -f x) (fun x => -f₁ x) (fun x => -f₂ x) (fun x => -f₃ x) :=
    ⟨h.cont0.neg, h.cont1.neg, h.cont2.neg, fun t ht => (h.deriv0 t ht).neg,
      fun t ht => (h.deriv1 t ht).neg, fun t ht => (h.deriv2 t ht).neg⟩
  have hupper := cubicTaylor_upper (C := -L) hneg (by simp [h₂₀])
    (fun t ht => neg_le_neg (h3 t ht))
  intro x hx
  have hp := hupper x hx
  linarith

/-- The exact cancellation-free inequality μG_μ−G≤C μ³/3. -/
theorem cancellation_bound {m C : ℝ} {f f₁ f₂ f₃ : ℝ → ℝ}
    (h : Jet3 m f f₁ f₂ f₃) (h₀ : f 0 = 0) (h₂₀ : f₂ 0 = 0)
    (h3 : ∀ t ∈ Ioo (0 : ℝ) m, f₃ t ≤ C) :
    ∀ x ∈ Icc (0 : ℝ) m, x * f₁ x - f x ≤ C * x ^ 3 / 3 := by
  have hs := second_le_linear h h₂₀ h3
  have hc : ContinuousOn (fun t => t * f₁ t - f t) (Icc 0 m) :=
    (continuous_id.continuousOn.mul h.cont1).sub h.cont0
  have hd : ∀ t ∈ Ioo (0 : ℝ) m, HasDerivAt (fun x => x * f₁ x - f x) (t * f₂ t) t := by
    intro t ht
    have hd' : HasDerivAt (fun x => x * f₁ x - f x) (1 * f₁ t + t * f₂ t - f₁ t) t :=
      ((hasDerivAt_id t).mul (h.deriv1 t ht)).sub (h.deriv0 t ht)
    convert hd' using 1
    ring
  have hp : ContinuousOn (fun t : ℝ => C * t ^ 3 / 3) (Icc 0 m) := by fun_prop
  have hb := derivative_bound_from_zero hc hp hd (fun t _ => cubic3_derivative C t)
    (fun t ht => by
      have hle := mul_le_mul_of_nonneg_left (hs t ⟨ht.1.le, ht.2.le⟩) ht.1.le
      calc
        t * f₂ t ≤ t * (C * t) := hle
        _ = C * t ^ 2 := by ring)
  intro x hx
  simpa [h₀] using hb x hx

/-- At a positive root, the fixed-amplitude shooting derivative is strictly negative. -/
theorem root_derivative_negative {m C x : ℝ} {f f₁ f₂ f₃ : ℝ → ℝ}
    (h : Jet3 m f f₁ f₂ f₃) (h₀ : f 0 = 0) (h₂₀ : f₂ 0 = 0) (hC : C < 0)
    (h3 : ∀ t ∈ Ioo (0 : ℝ) m, f₃ t ≤ C)
    (hx : x ∈ Ioc (0 : ℝ) m) (hroot : f x = 0) : f₁ x < 0 := by
  have hb := cancellation_bound h h₀ h₂₀ h3 x ⟨hx.1.le, hx.2⟩
  rw [hroot, sub_zero] at hb
  have hnegative : C * x ^ 3 / 3 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hC (pow_pos hx.1 3)) (by norm_num)
  have hprod : x * f₁ x < 0 := hb.trans_lt hnegative
  by_contra! hn
  exact (not_lt_of_ge (mul_nonneg hx.1.le hn)) hprod

/-- The lower amplitude bracket (a=2, initial first derivative zero). -/
theorem lower_amplitude_bracket {m C x : ℝ} {f f₁ f₂ f₃ : ℝ → ℝ}
    (h : Jet3 m f f₁ f₂ f₃) (h₀ : f 0 = 0) (h₁₀ : f₁ 0 = 0) (h₂₀ : f₂ 0 = 0)
    (hC : C < 0) (h3 : ∀ t ∈ Ioo (0 : ℝ) m, f₃ t ≤ C)
    (hx : x ∈ Ioc (0 : ℝ) m) : f x < 0 := by
  have hu := cubicTaylor_upper h h₂₀ h3 x ⟨hx.1.le, hx.2⟩
  have hu' : f x ≤ C * x ^ 3 / 6 := by simpa [h₀, h₁₀] using hu
  exact hu'.trans_lt (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hC (pow_pos hx.1 3)) (by norm_num))

/-- Positive upper bracket from a checked rational lower slope and a negative
third-derivative lower envelope. -/
theorem upper_amplitude_bracket {m L d x : ℝ} {f f₁ f₂ f₃ : ℝ → ℝ}
    (h : Jet3 m f f₁ f₂ f₃) (h₀ : f 0 = 0) (h₂₀ : f₂ 0 = 0)
    (hL : L ≤ 0) (hfirst : d ≤ f₁ 0) (hmargin : 0 < d + L * m ^ 2 / 6)
    (h3 : ∀ t ∈ Ioo (0 : ℝ) m, L ≤ f₃ t) (hx : x ∈ Ioc (0 : ℝ) m) : 0 < f x := by
  have hlow := cubicTaylor_lower h h₂₀ h3 x ⟨hx.1.le, hx.2⟩
  have hlo : f₁ 0 * x + L * x ^ 3 / 6 ≤ f x := by simpa [h₀] using hlow
  have hm : 0 ≤ m := hx.1.le.trans hx.2
  have hsq := (sq_le_sq₀ hx.1.le hm).2 hx.2
  have ht : L * m ^ 2 ≤ L * x ^ 2 := mul_le_mul_of_nonpos_left hsq hL
  have hinner : d + L * m ^ 2 / 6 ≤ f₁ 0 + L * x ^ 2 / 6 :=
    add_le_add hfirst (div_le_div_of_nonneg_right ht (by norm_num))
  have hprod : 0 < x * (f₁ 0 + L * x ^ 2 / 6) := mul_pos hx.1 (hmargin.trans_le hinner)
  have heq : x * (f₁ 0 + L * x ^ 2 / 6) = f₁ 0 * x + L * x ^ 3 / 6 := by ring
  rw [heq] at hprod
  exact hprod.trans_le hlo

/-- Pure algebra at the differentiated implicit shooting root. -/
theorem amplitude_derivative_positive {Ga Gmu A' : ℝ}
    (ha : 0 < Ga) (hmu : Gmu < 0) (hroot : Ga * A' + Gmu = 0) : 0 < A' := by
  by_contra! hn
  have hnon : Ga * A' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hn
  linarith

theorem reflected_endpoint_band {w₁ w₂ W₁ W₂ E L U : ℝ}
    (h₁ : |w₁ - W₁| ≤ E) (h₂ : |w₂ - W₂| ≤ E)
    (hl : L ≤ W₁ + W₂) (hu : W₁ + W₂ ≤ U) : L - 2 * E ≤ w₁ + w₂ ∧ w₁ + w₂ ≤ U + 2 * E := by
  have ha := abs_le.mp h₁
  have hb := abs_le.mp h₂
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

def aUpper : ℝ := 4047 / 2000
def mCert : ℝ := 1 / 2
def g3CandidateLower : ℝ := -31418958417029 / 281474976710656
def g3CandidateUpper : ℝ := -13267514827087 / 281474976710656
def wErrorCert : ℝ := 1077643769927 / 200000000000000
def g3LowerCert : ℝ := -210279882613860220807693 / 1717986918400000000000000
def g3UpperCert : ℝ := -62464705057746224504807 / 1717986918400000000000000

/-- Exact scalars from certificate03_tight.json, checked in the real field. -/
theorem weak_rational_acceptance :
    g3CandidateLower - 2 * wErrorCert = g3LowerCert ∧
    g3CandidateUpper + 2 * wErrorCert = g3UpperCert ∧
    g3LowerCert ≤ 0 ∧ g3UpperCert < 0 ∧
    0 < 3 * (aUpper ^ 2 - 4) / 8 + g3LowerCert * mCert ^ 2 / 6 := by
  norm_num [g3CandidateLower, g3CandidateUpper, wErrorCert, g3LowerCert, g3UpperCert, aUpper, mCert]

theorem weak_cert_root_derivative_negative {x : ℝ} {f f₁ f₂ f₃ : ℝ → ℝ}
    (h : Jet3 mCert f f₁ f₂ f₃) (h₀ : f 0 = 0) (h₂₀ : f₂ 0 = 0)
    (h3 : ∀ t ∈ Ioo (0 : ℝ) mCert, f₃ t ≤ g3UpperCert)
    (hx : x ∈ Ioc (0 : ℝ) mCert) (hr : f x = 0) : f₁ x < 0 :=
  root_derivative_negative h h₀ h₂₀ weak_rational_acceptance.2.2.2.1 h3 hx hr

#print axioms cancellation_bound
#print axioms root_derivative_negative
#print axioms lower_amplitude_bracket
#print axioms upper_amplitude_bracket
#print axioms amplitude_derivative_positive
#print axioms weak_rational_acceptance
#print axioms weak_cert_root_derivative_negative

end UnimodalityWeak
