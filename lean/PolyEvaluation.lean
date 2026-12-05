module

public import UnimodalInteger
public import BernsteinBounds
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Real semantics of the executable integer polynomial list operations. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace OdaniUnimodal.Replay

noncomputable def evalPoly : Poly→ℝ→ℝ
  | [], _ => 0
  | a::p, z => (a:ℝ)+z*evalPoly p z

theorem eval_add (p q : Poly) (z : ℝ) :
    evalPoly (add p q) z = evalPoly p z+evalPoly q z := by
  induction p generalizing q with
  | nil => simp [add,evalPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [add,evalPoly]
    | cons b q =>
      simp only [add,evalPoly,Int.cast_add,ih q]
      ring

theorem eval_scale (c : Int) (p : Poly) (z : ℝ) :
    evalPoly (scale c p) z = (c:ℝ)*evalPoly p z := by
  induction p with
  | nil => simp [scale,evalPoly]
  | cons a p ih =>
    simp only [scale,List.map_cons,evalPoly,Int.cast_mul]
    rw [show evalPoly (List.map (c*·) p) z = (c:ℝ)*evalPoly p z from ih]
    ring

theorem eval_mul (p q : Poly) (z : ℝ) :
    evalPoly (mul p q) z = evalPoly p z*evalPoly q z := by
  induction p with
  | nil => simp [mul,evalPoly]
  | cons a p ih =>
    cases p with
    | nil => simp [mul,evalPoly,eval_scale]
    | cons b p =>
      simp only [mul,eval_add,eval_scale,evalPoly,Int.cast_zero,zero_add]
      rw [ih]
      simp only [evalPoly]
      ring

theorem eval_derivativeAux_succ (p : Poly) (k : Nat) (z : ℝ) :
    evalPoly (derivativeAux (k+1) p) z = evalPoly (derivativeAux k p) z+evalPoly p z := by
  induction p generalizing k with
  | nil => simp [derivativeAux,evalPoly]
  | cons a p ih =>
    simp only [derivativeAux,evalPoly,Int.cast_mul,Int.ofNat_eq_natCast,Int.cast_natCast,
      Nat.cast_add,Nat.cast_one]
    rw [ih (k+1)]
    simp only [Int.cast_add, Int.cast_one, Int.cast_natCast]
    ring

theorem eval_derivativeAux_zero (p : Poly) (z : ℝ) :
    evalPoly (derivativeAux 0 p) z = z*evalPoly (derivative p) z := by
  cases p <;> simp [derivativeAux,derivative,evalPoly]

theorem eval_derivative_cons (a : Int) (p : Poly) (z : ℝ) :
    evalPoly (derivative (a::p)) z = evalPoly p z+z*evalPoly (derivative p) z := by
  change evalPoly (derivativeAux (0+1) p) z = _
  rw [eval_derivativeAux_succ,eval_derivativeAux_zero]
  ring

theorem hasDerivAt_evalPoly (p : Poly) (z : ℝ) :
    HasDerivAt (evalPoly p) (evalPoly (derivative p) z) z := by
  induction p with
  | nil => simpa [evalPoly,derivative,derivativeAux] using (hasDerivAt_const z (0:ℝ))
  | cons a p ih =>
    have hm : HasDerivAt (fun x : ℝ => x*evalPoly p x)
        (1*evalPoly p z+z*evalPoly (derivative p) z) z := (hasDerivAt_id' z).fun_mul ih
    have h : HasDerivAt (fun x : ℝ => (a:ℝ)+x*evalPoly p x)
        (1*evalPoly p z+z*evalPoly (derivative p) z) z := hm.const_add (a:ℝ)
    rw [eval_derivative_cons]
    change HasDerivAt (fun x : ℝ => (a:ℝ)+x*evalPoly p x) _ z
    simpa only [one_mul] using h

theorem eval_eq_sum_range (p : Poly) (n : Nat) (h : p.length≤n) (z : ℝ) :
    evalPoly p z = ∑ j∈range n, (coeff p j:ℝ)*z^j := by
  induction n generalizing p with
  | zero =>
    have hp : p=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp h)
    subst p
    simp [evalPoly]
  | succ n ih =>
    cases p with
    | nil => simp [evalPoly,coeff]
    | cons a p =>
      have hp : p.length≤n := by simpa using h
      have hs : (∑ j∈range n, (coeff (a::p) (j+1):ℝ)*z^(j+1)) =
          z*(∑ j∈range n, (coeff p j:ℝ)*z^j) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro j _
        simp [coeff,pow_succ']
        ring
      rw [sum_range_succ',hs]
      simp [evalPoly,coeff,ih p hp,add_comm]

theorem dot_eq_sum_range (w p : Poly) :
    dot w p = ∑ j∈range w.length, coeff w j*coeff p j := by
  induction w generalizing p with
  | nil => simp [dot]
  | cons a w ih =>
    cases p with
    | nil => simp [dot,coeff]
    | cons b p =>
      simp only [List.length_cons,dot]
      rw [sum_range_succ',ih]
      simp [coeff,add_comm]

theorem dot_add_right (w p q : Poly) : dot w (add p q)=dot w p+dot w q := by
  induction w generalizing p q with
  | nil => simp [dot]
  | cons a w ih =>
    cases p <;> cases q <;> simp [add,dot,ih,mul_add,add_assoc,add_left_comm,add_comm]

theorem dot_scale_right (w p : Poly) (c : Int) : dot w (scale c p)=c*dot w p := by
  induction w generalizing p with
  | nil => simp [dot]
  | cons a w ih =>
    cases p with
    | nil => simp [scale,dot]
    | cons b p =>
      simp only [scale,List.map_cons,dot]
      rw [show dot w (List.map (c*·) p)=c*dot w p from ih p]
      ring

theorem applyWeights_add_scale (w : List Poly) (p q : Poly) (c : Int) :
    applyWeights w (add p (scale c q)) =
      List.zipWith (fun a b => a+c*b) (applyWeights w p) (applyWeights w q) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [applyWeights,dot_add_right,dot_scale_right]

end OdaniUnimodal.Replay

#print axioms OdaniUnimodal.Replay.eval_add
#print axioms OdaniUnimodal.Replay.eval_mul
#print axioms OdaniUnimodal.Replay.hasDerivAt_evalPoly
#print axioms OdaniUnimodal.Replay.eval_eq_sum_range
#print axioms OdaniUnimodal.Replay.dot_eq_sum_range
#print axioms OdaniUnimodal.Replay.applyWeights_add_scale
