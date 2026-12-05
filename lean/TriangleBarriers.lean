module

public import BarrierComparison
public import BernsteinBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Real-valued interpretation of the triangular normalized sensitivity
barriers. The existing fixed-amplitude speed comparison is re-used; the new
signed r,s comparisons have no positivity premise on those variations. -/

@[expose] public section

open Set

namespace OdaniUnimodal

theorem linear_upper {l r : ℝ} {x y dx dy k f : ℝ → ℝ}
    (hl : 0 ≤ l) (hx : ContinuousOn x (Icc l r)) (hy : ContinuousOn y (Icc l r))
    (hdx : ∀ t ∈ Ioo l r, HasDerivAt x (dx t) t)
    (hdy : ∀ t ∈ Ioo l r, HasDerivAt y (dy t) t)
    (hk : ∀ t ∈ Ioo l r, 0 ≤ k t)
    (heq : ∀ t ∈ Ioo l r, t*dx t+k t*x t-f t=0)
    (hres : ∀ t ∈ Ioo l r, 0≤t*dy t+k t*y t-f t)
    (hstart : x l ≤ y l) : ∀ t ∈ Icc l r, x t ≤ y t := by
  have H : ∀ t ∈ Icc l r, x t-y t≤0 := by
    refine OdaniCompact.nonpositive_of_deriv_nonpos_when_pos (hx.sub hy) ?_ ?_ (sub_nonpos.mpr hstart)
    · intro t ht
      exact ((hdx t ht).sub (hdy t ht)).differentiableAt
    · intro t ht hpos
      have hd : HasDerivAt (fun s => x s-y s) (dx t-dy t) t := (hdx t ht).sub (hdy t ht)
      rw [hd.deriv]
      have ht0 : 0<t := hl.trans_lt ht.1
      have hprod := mul_nonneg (hk t ht) hpos.le
      have hb : t*(dx t-dy t)≤0 := by nlinarith [heq t ht,hres t ht,hprod]
      exact nonpos_of_mul_nonpos_right hb ht0
  exact fun t ht => sub_nonpos.mp (H t ht)

theorem linear_lower {l r : ℝ} {x y dx dy k f : ℝ → ℝ}
    (hl : 0 ≤ l) (hx : ContinuousOn x (Icc l r)) (hy : ContinuousOn y (Icc l r))
    (hdx : ∀ t ∈ Ioo l r, HasDerivAt x (dx t) t)
    (hdy : ∀ t ∈ Ioo l r, HasDerivAt y (dy t) t)
    (hk : ∀ t ∈ Ioo l r, 0 ≤ k t)
    (heq : ∀ t ∈ Ioo l r, t*dx t+k t*x t-f t=0)
    (hres : ∀ t ∈ Ioo l r, t*dy t+k t*y t-f t≤0)
    (hstart : y l ≤ x l) : ∀ t ∈ Icc l r, y t ≤ x t := by
  have H : ∀ t ∈ Icc l r, y t-x t≤0 := by
    refine OdaniCompact.nonpositive_of_deriv_nonpos_when_pos (hy.sub hx) ?_ ?_ (sub_nonpos.mpr hstart)
    · intro t ht
      exact ((hdy t ht).sub (hdx t ht)).differentiableAt
    · intro t ht hpos
      have hd : HasDerivAt (fun s => y s-x s) (dy t-dx t) t := (hdy t ht).sub (hdx t ht)
      rw [hd.deriv]
      have ht0 : 0<t := hl.trans_lt ht.1
      have hprod := mul_nonneg (hk t ht) hpos.le
      have hb : t*(dy t-dx t)≤0 := by nlinarith [heq t ht,hres t ht,hprod]
      exact nonpos_of_mul_nonpos_right hb ht0
  exact fun t ht => sub_nonpos.mp (H t ht)

noncomputable def firstResidual (t u force p dp : ℝ) : ℝ :=
  u^2*(t*dp+2*p-force)+2*(1-t^2)*p

noncomputable def secondResidual (t u p s ds : ℝ) : ℝ :=
  u^3*(t*ds+3*s)+2*(1-t^2)*u*s-4*(1-t^2)*p^2

theorem first_residual_factor {t u force p dp : ℝ} (hu : 0<u) :
    firstResidual t u force p dp = u^2*(t*dp+(2+2*(1-t^2)/u^2)*p-force) := by
  unfold firstResidual
  field_simp [hu.ne']
  ring

theorem second_residual_factor {t u p s ds : ℝ} (hu : 0<u) :
    secondResidual t u p s ds =
      u^3*(t*ds+(3+2*(1-t^2)/u^2)*s-4*(1-t^2)*p^2/u^3) := by
  unfold secondResidual
  field_simp [hu.ne']
  ring

private theorem one_sub_sq_nonneg {t : ℝ} (ht : 0<t) (h1 : t≤1) : 0≤1-t^2 := by
  have h := mul_nonneg ht.le (sub_nonneg.mpr h1)
  nlinarith

private theorem first_coeff_nonneg {t u : ℝ} (ht : 0<t) (h1 : t≤1) :
    0≤2+2*(1-t^2)/u^2 := by
  exact add_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) (one_sub_sq_nonneg ht h1)) (sq_nonneg u))

private theorem second_coeff_nonneg {t u : ℝ} (ht : 0<t) (h1 : t≤1) :
    0≤3+2*(1-t^2)/u^2 := by
  exact add_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) (one_sub_sq_nonneg ht h1)) (sq_nonneg u))

/-- First-variation upper envelope on a closed piece, including l=0. -/
theorem first_upper {l r : ℝ} {u force x y dx dy : ℝ → ℝ}
    (hl : 0≤l) (hr : r≤1)
    (hx : ContinuousOn x (Icc l r)) (hy : ContinuousOn y (Icc l r))
    (hdx : ∀ t ∈ Ioo l r, HasDerivAt x (dx t) t)
    (hdy : ∀ t ∈ Ioo l r, HasDerivAt y (dy t) t)
    (hu : ∀ t ∈ Ioo l r, 0<u t)
    (heq : ∀ t ∈ Ioo l r, firstResidual t (u t) (force t) (x t) (dx t)=0)
    (hres : ∀ t ∈ Ioo l r, 0≤firstResidual t (u t) (force t) (y t) (dy t))
    (hstart : x l≤y l) : ∀ t ∈ Icc l r, x t≤y t := by
  refine linear_upper (k:=fun t => 2+2*(1-t^2)/(u t)^2) (f:=force)
    hl hx hy hdx hdy ?_ ?_ ?_ hstart
  · intro t ht; exact first_coeff_nonneg (hl.trans_lt ht.1) (ht.2.le.trans hr)
  · intro t ht
    have h := heq t ht
    rw [first_residual_factor (hu t ht)] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (hu t ht).ne')
  · intro t ht
    have h := hres t ht
    rw [first_residual_factor (hu t ht)] at h
    exact nonneg_of_mul_nonneg_right h (pow_pos (hu t ht) _)

theorem first_lower {l r : ℝ} {u force x y dx dy : ℝ → ℝ}
    (hl : 0≤l) (hr : r≤1)
    (hx : ContinuousOn x (Icc l r)) (hy : ContinuousOn y (Icc l r))
    (hdx : ∀ t ∈ Ioo l r, HasDerivAt x (dx t) t)
    (hdy : ∀ t ∈ Ioo l r, HasDerivAt y (dy t) t)
    (hu : ∀ t ∈ Ioo l r, 0<u t)
    (heq : ∀ t ∈ Ioo l r, firstResidual t (u t) (force t) (x t) (dx t)=0)
    (hres : ∀ t ∈ Ioo l r, firstResidual t (u t) (force t) (y t) (dy t)≤0)
    (hstart : y l≤x l) : ∀ t ∈ Icc l r, y t≤x t := by
  refine linear_lower (k:=fun t => 2+2*(1-t^2)/(u t)^2) (f:=force)
    hl hx hy hdx hdy ?_ ?_ ?_ hstart
  · intro t ht; exact first_coeff_nonneg (hl.trans_lt ht.1) (ht.2.le.trans hr)
  · intro t ht
    have h := heq t ht
    rw [first_residual_factor (hu t ht)] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (hu t ht).ne')
  · intro t ht
    have h := hres t ht
    rw [first_residual_factor (hu t ht)] at h
    exact nonpos_of_mul_nonpos_right h (pow_pos (hu t ht) _)

theorem second_upper {l r : ℝ} {u p x y dx dy : ℝ → ℝ}
    (hl : 0≤l) (hr : r≤1)
    (hx : ContinuousOn x (Icc l r)) (hy : ContinuousOn y (Icc l r))
    (hdx : ∀ t ∈ Ioo l r, HasDerivAt x (dx t) t)
    (hdy : ∀ t ∈ Ioo l r, HasDerivAt y (dy t) t)
    (hu : ∀ t ∈ Ioo l r, 0<u t)
    (heq : ∀ t ∈ Ioo l r, secondResidual t (u t) (p t) (x t) (dx t)=0)
    (hres : ∀ t ∈ Ioo l r, 0≤secondResidual t (u t) (p t) (y t) (dy t))
    (hstart : x l≤y l) : ∀ t ∈ Icc l r, x t≤y t := by
  refine linear_upper (k:=fun t => 3+2*(1-t^2)/(u t)^2)
    (f:=fun t => 4*(1-t^2)*(p t)^2/(u t)^3) hl hx hy hdx hdy ?_ ?_ ?_ hstart
  · intro t ht; exact second_coeff_nonneg (hl.trans_lt ht.1) (ht.2.le.trans hr)
  · intro t ht
    have h := heq t ht
    rw [second_residual_factor (hu t ht)] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (hu t ht).ne')
  · intro t ht
    have h := hres t ht
    rw [second_residual_factor (hu t ht)] at h
    exact nonneg_of_mul_nonneg_right h (pow_pos (hu t ht) _)

theorem second_lower {l r : ℝ} {u p x y dx dy : ℝ → ℝ}
    (hl : 0≤l) (hr : r≤1)
    (hx : ContinuousOn x (Icc l r)) (hy : ContinuousOn y (Icc l r))
    (hdx : ∀ t ∈ Ioo l r, HasDerivAt x (dx t) t)
    (hdy : ∀ t ∈ Ioo l r, HasDerivAt y (dy t) t)
    (hu : ∀ t ∈ Ioo l r, 0<u t)
    (heq : ∀ t ∈ Ioo l r, secondResidual t (u t) (p t) (x t) (dx t)=0)
    (hres : ∀ t ∈ Ioo l r, secondResidual t (u t) (p t) (y t) (dy t)≤0)
    (hstart : y l≤x l) : ∀ t ∈ Icc l r, y t≤x t := by
  refine linear_lower (k:=fun t => 3+2*(1-t^2)/(u t)^2)
    (f:=fun t => 4*(1-t^2)*(p t)^2/(u t)^3) hl hx hy hdx hdy ?_ ?_ ?_ hstart
  · intro t ht; exact second_coeff_nonneg (hl.trans_lt ht.1) (ht.2.le.trans hr)
  · intro t ht
    have h := heq t ht
    rw [second_residual_factor (hu t ht)] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (hu t ht).ne')
  · intro t ht
    have h := hres t ht
    rw [second_residual_factor (hu t ht)] at h
    exact nonpos_of_mul_nonpos_right h (pow_pos (hu t ht) _)

/-- The rectangle first-variation residual can be checked at both u
envelopes and the upper forcing endpoint, even when p is signed. -/
theorem first_residual_upper_from_bounds {t ul u uh force fmax p dp : ℝ}
    (hul : 0≤ul) (hlo : ul≤u) (hhi : u≤uh) (hf : force≤fmax)
    (hL : 0≤firstResidual t ul fmax p dp)
    (hU : 0≤firstResidual t uh fmax p dp) : 0≤firstResidual t u force p dp := by
  have hsL := pow_le_pow_left₀ hul hlo 2
  have hsU := pow_le_pow_left₀ (hul.trans hlo) hhi 2
  have h := OdaniCompact.affine_nonneg_of_endpoints hsL hsU
    (a:=2*(1-t^2)*p) (b:=t*dp+2*p-fmax)
    (by unfold firstResidual at hL; linarith) (by unfold firstResidual at hU; linarith)
  unfold firstResidual
  have hm := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hf)
  nlinarith

theorem first_residual_lower_from_bounds {t ul u uh force fmin p dp : ℝ}
    (hul : 0≤ul) (hlo : ul≤u) (hhi : u≤uh) (hf : fmin≤force)
    (hL : firstResidual t ul fmin p dp≤0)
    (hU : firstResidual t uh fmin p dp≤0) : firstResidual t u force p dp≤0 := by
  have hsL := pow_le_pow_left₀ hul hlo 2
  have hsU := pow_le_pow_left₀ (hul.trans hlo) hhi 2
  have h := OdaniCompact.affine_nonpos_of_endpoints hsL hsU
    (a:=2*(1-t^2)*p) (b:=t*dp+2*p-fmin)
    (by unfold firstResidual at hL; linarith) (by unfold firstResidual at hU; linarith)
  unfold firstResidual
  have hm := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hf)
  nlinarith

/-- Finite piece induction; the local upper/lower barrier lemmas provide
the step, and exact seam values provide the same predicate at either end. -/
theorem finite_chain {P : ℕ → Prop} (n : ℕ) (h0 : P 0)
    (hstep : ∀ i<n, P i → P (i+1)) : P n := by
  induction n with
  | zero => exact h0
  | succ n ih => exact hstep n (Nat.lt_succ_self n) (ih (fun i hi => hstep i (hi.trans (Nat.lt_succ_self n))))

end OdaniUnimodal

#print axioms OdaniUnimodal.linear_upper
#print axioms OdaniUnimodal.linear_lower
#print axioms OdaniUnimodal.first_upper
#print axioms OdaniUnimodal.first_lower
#print axioms OdaniUnimodal.second_upper
#print axioms OdaniUnimodal.second_lower
#print axioms OdaniUnimodal.first_residual_upper_from_bounds
#print axioms OdaniUnimodal.first_residual_lower_from_bounds
#print axioms OdaniUnimodal.finite_chain
