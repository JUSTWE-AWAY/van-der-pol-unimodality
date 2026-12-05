import WeakTensorAlgebra
import PolyEvaluation

set_option Elab.async false

namespace UnimodalityKernel

noncomputable section

open OdaniUnimodal.Replay

private theorem vecValue_as_poly (p : Vec) (x : ℝ) : vecValue p x=evalPoly p x := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    change (c:ℝ)+x*vecValue p x = (c:ℝ)+x*evalPoly p x
    rw [ih]

private theorem horner_scale (p : List ℝ) (s x : ℝ) :
    hornerValue (p.map (s*·)) x=s*hornerValue p x := by
  induction p with
  | nil => simp [hornerValue]
  | cons a p ih =>
    change s*a+x*hornerValue (p.map (s*·)) x=s*(a+x*hornerValue p x)
    rw [ih]
    ring

private theorem matValue_scale (s : ℤ) (p : Mat) (y z : ℝ) :
    matValue (scaleMat s p) y z=(s:ℝ)*matValue p y z := by
  have hv (v : Vec) : vecValue (scaleVec s v) z=(s:ℝ)*vecValue v z := by
    simp only [vecValue_as_poly,scaleVec]
    exact eval_scale s v z
  simp only [matValue,scaleMat,List.map_map,Function.comp_def,hv]
  simpa only [List.map_map,Function.comp_def] using
    horner_scale (p.map fun v => vecValue v z) (s:ℝ) y

def addColumns : Mat→Mat→Mat
  | [], q => q
  | p, [] => p
  | a::p,b::q => add a b :: addColumns p q

theorem addColumns_eval (p q : Mat) (y z : ℝ) :
    matValue (addColumns p q) y z=matValue p y z+matValue q y z := by
  induction p generalizing q with
  | nil => simp [addColumns,matValue,hornerValue]
  | cons a p ih =>
    cases q with
    | nil => simp [addColumns,matValue,hornerValue]
    | cons b q =>
      change vecValue (add a b) z+y*matValue (addColumns p q) y z=
        vecValue a z+y*matValue p y z+(vecValue b z+y*matValue q y z)
      rw [ih]
      simp only [vecValue_as_poly,eval_add]
      ring

/-- The exact slice after substitution of an integer time coordinate. -/
def integerTimeSlice (s : ℤ) : Tensor → Mat
  | [] => []
  | m::p => addColumns m (scaleMat s (integerTimeSlice s p))

theorem integerTimeSlice_eval (s : ℤ) (p : Tensor) (y z : ℝ) :
    matValue (integerTimeSlice s p) y z=tensorValue p (s:ℝ) y z := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    change matValue (addColumns m (scaleMat s (integerTimeSlice s p))) y z =
      matValue m y z+(s:ℝ)*tensorValue p (s:ℝ) y z
    rw [addColumns_eval,matValue_scale,ih]

private def derivativeColumns (k : ℕ) : Tensor→Tensor
  | [] => []
  | m::p => scaleMat (Int.ofNat k) m :: derivativeColumns (k+1) p

private theorem derivativeColumns_eq (p : Tensor) (k : ℕ) :
    List.zipWith (fun n m => scaleMat (Int.ofNat n) m) (List.range' k p.length) p =
      derivativeColumns k p := by
  induction p generalizing k with
  | nil => rfl
  | cons m p ih =>
    rw [List.length_cons,List.range'_succ,List.zipWith_cons_cons,derivativeColumns,ih]

private theorem timeDerivative_eq (p : Tensor) : timeDerivative p = derivativeColumns 1 p.tail := by
  cases p with
  | nil => rfl
  | cons m p =>
    simp only [timeDerivative,List.range_eq_range',List.length_cons,List.range'_succ,
      List.zipWith_cons_cons,List.drop_succ_cons,List.drop_zero,List.tail_cons,zero_add]
    exact derivativeColumns_eq p 1

private theorem value_columns_cons (m : Mat) (p : Tensor) (x y z : ℝ) :
    tensorValue (m::p) x y z=matValue m y z+x*tensorValue p x y z := rfl

private theorem derivativeColumn_step (p : Tensor) (k : ℕ) (x y z : ℝ) :
    tensorValue (derivativeColumns (k+1) p) x y z =
      tensorValue (derivativeColumns k p) x y z+tensorValue p x y z := by
  induction p generalizing k with
  | nil => simp [derivativeColumns,tensorValue,hornerValue]
  | cons m p ih =>
    simp only [derivativeColumns,value_columns_cons,matValue_scale,Int.ofNat_eq_natCast,
      Int.cast_natCast,Nat.cast_add,Nat.cast_one]
    rw [ih (k+1)]
    push_cast
    ring

private theorem derivativeColumn_zero (p : Tensor) (x y z : ℝ) :
    tensorValue (derivativeColumns 0 p) x y z=x*tensorValue (timeDerivative p) x y z := by
  cases p with
  | nil => simp [derivativeColumns,timeDerivative,tensorValue,hornerValue]
  | cons m p =>
    simp [derivativeColumns,timeDerivative_eq,value_columns_cons,matValue_scale]

theorem hasDerivAt_tensorValue (p : Tensor) (x y z : ℝ) :
    HasDerivAt (fun s => tensorValue p s y z) (tensorValue (timeDerivative p) x y z) x := by
  induction p with
  | nil => exact hasDerivAt_const x (0:ℝ)
  | cons m p ih =>
    have h := ((hasDerivAt_id' x).fun_mul ih).const_add (matValue m y z)
    have hd : tensorValue (timeDerivative (m::p)) x y z =
        tensorValue p x y z+x*tensorValue (timeDerivative p) x y z := by
      rw [timeDerivative_eq,List.tail_cons,show (1:ℕ)=0+1 from rfl,derivativeColumn_step,derivativeColumn_zero]
      ring
    rw [hd]
    simpa only [value_columns_cons,one_mul] using h

#print axioms integerTimeSlice_eval
#print axioms hasDerivAt_tensorValue

end

end UnimodalityKernel
