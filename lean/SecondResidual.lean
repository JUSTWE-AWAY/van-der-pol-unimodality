module

public import ResidualSigns
public import TensorResidual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace OdaniUnimodal.Replay

open OdaniUnimodal

private theorem length_mul_le (p q : Poly) : (mul p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    cases p with
    | nil => simp [mul, scale]
    | cons b p =>
      apply length_add_le
      · simp [scale]
      · simp only [List.length_cons] at ih ⊢
        omega

private def rProducts (rl rh : Poly) : List Poly := [mul rl rl, mul rl rh, mul rh rh]

private def sForce (sp : Space) (h : ℤ) (p : Poly) : Poly :=
  scale (12*h*Q^2) (mul sp.c p)

private def sBase (sp : Space) (h : ℤ) (w ul uh : Poly) (k : ℕ) : Poly :=
  let vl := mul ul ul
  let vh := mul uh uh
  let products := [mul vl ul, mul vl uh, mul vh ul, mul vh uh]
  let lin := add (scale (3-(k:ℤ)) ul) (scale k uh)
  add (scale (3*T^2) (mul (products[k]?.getD []) (weightedDerivative sp h 3 w)))
    (scale (2*h*Q^2) (mul (mul sp.c w) lin))

private theorem eval_sBase {t h : ℤ} {w ul uh : Poly} {x : ℝ} (hh : h ≠ 0) (k : Fin 4) :
    evalPoly (sBase (space t h) h w ul uh k) x =
      (3*(h:ℝ)*(T:ℝ)^2*(Q:ℝ)^4) *
        secondUControl (localTime t h x) (scaledValue ul x) (scaledValue uh x)
          (scaledValue w x) (scaledDeriv w h x) k := by
  fin_cases k <;> simp [sBase, secondUControl, localTime, scaledValue, scaledDeriv, eval_add,
    eval_mul, eval_scale, evalC, evalWeightedDerivative, T, Q] <;>
    field_simp [Int.cast_ne_zero.mpr hh] <;> ring

private theorem eval_sForce {t h : ℤ} {rl rh : Poly} {x : ℝ} (j : Fin 3) :
    evalPoly (sForce (space t h) h ((rProducts rl rh)[j.val]?.getD [])) x =
      (3*(h:ℝ)*(T:ℝ)^2*(Q:ℝ)^4) *
        secondRControl (localTime t h x) (scaledValue rl x) (scaledValue rh x) j := by
  fin_cases j <;> simp [sForce, rProducts, secondRControl, localTime, scaledValue,
    eval_mul, eval_scale, evalC, T, Q] <;> ring

private theorem length_sForce {t h : ℤ} {rl rh : Poly} (hl : rl.length ≤ 9)
    (hr : rh.length ≤ 9) (j : Fin 3) :
    (sForce (space t h) h ((rProducts rl rh)[j.val]?.getD [])).length ≤ 33 := by
  have hc : (space t h).c.length = 3 := rfl
  have hprod : (((rProducts rl rh)[j.val]?.getD []) : Poly).length ≤ 18 := by
    fin_cases j
    · exact (length_mul_le rl rl).trans (by omega)
    · exact (length_mul_le rl rh).trans (by omega)
    · exact (length_mul_le rh rh).trans (by omega)
  simpa only [sForce, scale, List.length_map] using
    (length_mul_le (space t h).c _).trans (by omega : _ ≤ 33)

theorem second_controls_signed_sound {t h want : ℤ} {w ul uh rl rh : Poly} {x : ℝ}
    (hh : 0 < h) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hl : rl.length ≤ 9) (hr : rh.length ≤ 9)
    (hcheck : sCheck (space t h) h want w ul uh rl rh = true) (k : Fin 4) (j : Fin 3) :
    0 ≤ (want:ℝ) *
      (secondUControl (localTime t h x) (scaledValue ul x) (scaledValue uh x)
        (scaledValue w x) (scaledDeriv w h x) k -
      secondRControl (localTime t h x) (scaledValue rl x) (scaledValue rh x) j) := by
  let sp := space t h
  let r := (rProducts rl rh)[j.val]?.getD []
  let f := sForce sp h r
  let b := sBase sp h w ul uh k
  let checks := fun k' => decide ((sBase sp h w ul uh k').length ≤ 33) &&
      ((rProducts rl rh).map (fun p => applyWeights weights32 (sForce sp h p))).all
        (fun l => (List.zipWith (fun a b => decide (0 ≤ want*(a-b)))
          (applyWeights weights32 (sBase sp h w ul uh k')) l).all id)
  change ((List.range 4).all checks) = true at hcheck
  have hc := List.all_eq_true.mp hcheck k.val (List.mem_range.mpr k.isLt)
  change (decide (b.length ≤ 33) &&
    ((rProducts rl rh).map (fun p => applyWeights weights32 (sForce sp h p))).all _) = true at hc
  rw [Bool.and_eq_true] at hc
  have hmem : r ∈ rProducts rl rh := by fin_cases j <;> simp [r, rProducts]
  have hmem' : applyWeights weights32 f ∈
      (rProducts rl rh).map (fun p => applyWeights weights32 (sForce sp h p)) :=
    List.mem_map.mpr ⟨r, hmem, rfl⟩
  have htest : (List.zipWith (fun a b => decide (0 ≤ want*(a-b)))
      (applyWeights weights32 b) (applyWeights weights32 f)).all id = true :=
    List.all_eq_true.mp hc.2 _ hmem'
  rw [weights32_eq, zip_weights, List.all_map] at htest
  have hlen : (add b (scale (-1) f)).length ≤ 33 :=
    length_add_le (of_decide_eq_true hc.1) (by simpa [scale] using length_sForce hl hr j)
  have hnum := eval_signed_rows (n := 32) (want := want) hlen hx hx1 (by
    intro row hrow
    rw [dot_add_right, dot_scale_right, neg_one_mul, ← sub_eq_add_neg]
    exact of_decide_eq_true (List.all_eq_true.mp htest row hrow))
  rw [eval_add, eval_scale, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at hnum
  change 0 ≤ (want:ℝ) * (evalPoly (sBase (space t h) h w ul uh k) x -
    evalPoly (sForce (space t h) h ((rProducts rl rh)[j.val]?.getD [])) x) at hnum
  rw [eval_sBase hh.ne', eval_sForce, ← mul_sub, mul_left_comm (want:ℝ)] at hnum
  exact nonneg_of_mul_nonneg_right hnum (by
    have hcast : 0 < (h:ℝ) := by exact_mod_cast hh
    norm_num [T,Q]
    positivity)

theorem second_residual_signed_sound {t h want : ℤ} {w ul uh rl rh : Poly} {x u p : ℝ}
    (hh : 0 < h) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hl : rl.length ≤ 9) (hr : rh.length ≤ 9)
    (hul : scaledValue ul x ≤ u) (huh : u ≤ scaledValue uh x)
    (hrl : scaledValue rl x ≤ p) (hrh : p ≤ scaledValue rh x)
    (hcheck : sCheck (space t h) h want w ul uh rl rh = true) :
    0 ≤ (want:ℝ) * secondResidual (localTime t h x) u p (scaledValue w x) (scaledDeriv w h x) := by
  have hs := fun k j => second_controls_signed_sound hh hx hx1 hl hr hcheck k j
  rcases lt_trichotomy want 0 with hn | rfl | hp
  · have hc : (want:ℝ) < 0 := by exact_mod_cast hn
    have h := second_residual_lower_from_tensor hul huh hrl hrh fun k j =>
      sub_nonpos.mp (nonpos_of_mul_nonneg_right (hs k j) hc)
    exact mul_nonneg_of_nonpos_of_nonpos hc.le h
  · norm_num
  · have hc : 0 < (want:ℝ) := by exact_mod_cast hp
    have h := second_residual_upper_from_tensor hul huh hrl hrh fun k j =>
      sub_nonneg.mp (nonneg_of_mul_nonneg_right (hs k j) hc)
    exact mul_nonneg hc.le h

#print axioms second_controls_signed_sound
#print axioms second_residual_signed_sound

end OdaniUnimodal.Replay
