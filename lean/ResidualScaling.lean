module

public import BernsteinReplay
public import BarrierComparison
public import TriangleBarriers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace OdaniUnimodal.Replay

noncomputable def localTime (t h : ℤ) (x : ℝ) : ℝ :=
  ((t : ℝ) + (h : ℝ)*x)/(T : ℝ)

noncomputable def scaledValue (v : Poly) (x : ℝ) : ℝ := evalPoly v x/(Q : ℝ)

noncomputable def scaledDeriv (v : Poly) (h : ℤ) (x : ℝ) : ℝ :=
  (T : ℝ)*evalPoly (derivative v) x/((h : ℝ)*(Q : ℝ))

noncomputable def forceU (beta sigma : ℤ) (mu t : ℝ) : ℝ :=
  (sigma : ℝ)*2*(mu/(M : ℝ))*((beta : ℝ)/(X : ℝ)*(1-t^2)^2-1)

noncomputable def forceR (beta sigma : ℤ) (t : ℝ) : ℝ :=
  (sigma : ℝ)*2*((beta : ℝ)/(X : ℝ)*(1-t^2)^2-1)

theorem evalZ (t h : ℤ) (x : ℝ) :
    evalPoly (space t h).z x = (t : ℝ)+(h : ℝ)*x := by
  simp [space, evalPoly]
  ring

theorem evalC (t h : ℤ) (x : ℝ) :
    evalPoly (space t h).c x = (T : ℝ)^2-((t : ℝ)+(h : ℝ)*x)^2 := by
  unfold space
  rw [eval_add, eval_scale, eval_mul]
  simp [evalPoly]
  ring

private theorem evalB (t h beta : ℤ) (x : ℝ) :
    evalPoly (bpoly (space t h) beta) x =
      (beta : ℝ)*((T : ℝ)^2-((t : ℝ)+(h : ℝ)*x)^2)^2-(X : ℝ)*(T : ℝ)^4 := by
  unfold bpoly
  rw [eval_add, eval_scale]
  have hc : (space t h).c2 = mul (space t h).c (space t h).c := rfl
  rw [hc, eval_mul, evalC]
  simp [evalPoly]
  ring

/-- The evaluated integer numerator is exactly a positive scale factor times
the analytic residual of the normalized speed equation. -/
theorem uNumerators_eval {t h beta sigma : ℤ} {v : Poly} {mu x : ℝ}
    (hh : h ≠ 0) :
    let (base,slope) := uNumerators (space t h) h beta sigma v
    evalPoly base x + mu * evalPoly slope x =
      ((h : ℝ)*(X : ℝ)*(T : ℝ)^5*(M : ℝ)*(Q : ℝ)^2) *
        OdaniCompact.shootResidual (forceU beta sigma mu) (localTime t h x)
          (scaledValue v x) (scaledDeriv v h x) := by
  dsimp only [uNumerators]
  simp only [eval_add, eval_scale, eval_mul, evalZ, evalC, evalB, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat, Int.cast_neg]
  unfold OdaniCompact.shootResidual localTime scaledValue scaledDeriv forceU
  norm_num [T, M, X, Q]
  field_simp [Int.cast_ne_zero.mpr hh]
  ring

theorem evalWeightedDerivative (t h w : ℤ) (v : Poly) (x : ℝ) :
    evalPoly (weightedDerivative (space t h) h w v) x =
      ((t:ℝ)+(h:ℝ)*x)*evalPoly (derivative v) x+(w:ℝ)*(h:ℝ)*evalPoly v x := by
  unfold weightedDerivative
  simp [eval_add, eval_mul, eval_scale, evalZ]

/-- Exact scaling of the first variation polynomial, using either speed
envelope as the candidate speed. -/
theorem rNumerator_eval {t h beta sigma : ℤ} {v w : Poly} {x : ℝ} (hh : h ≠ 0) :
    evalPoly (rNumerator (space t h) h beta sigma w (mul v v)) x =
      ((h : ℝ)*(X : ℝ)*(T : ℝ)^4*(Q : ℝ)^3) *
      OdaniUnimodal.firstResidual (localTime t h x) (scaledValue v x)
        (forceR beta sigma (localTime t h x)) (scaledValue w x) (scaledDeriv w h x) := by
  unfold rNumerator
  simp only [eval_add, eval_scale, eval_mul, evalWeightedDerivative, evalB, evalC,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg]
  unfold OdaniUnimodal.firstResidual localTime scaledValue scaledDeriv forceR
  norm_num [T, X, Q]
  field_simp [Int.cast_ne_zero.mpr hh]
  ring

#print axioms uNumerators_eval
#print axioms rNumerator_eval

end OdaniUnimodal.Replay
