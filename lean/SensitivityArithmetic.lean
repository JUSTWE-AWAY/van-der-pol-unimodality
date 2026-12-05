module

public import WeakMonotonicity
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Tactic.Positivity

/-! Verified coefficient range principles and the exact scalar error-recursion
inequalities used by certificate03_tight.json. -/

@[expose] public section
noncomputable section

namespace UnimodalityWeak

structure IntTerm where
  coeff : ℤ
  i : ℕ
  j : ℕ
  k : ℕ
  deriving DecidableEq, Repr

def evalTerm (s : IntTerm) (x y z : ℝ) : ℝ := (s.coeff : ℝ) * x ^ s.i * y ^ s.j * z ^ s.k

def evalPoly (p : List IntTerm) (x y z : ℝ) : ℝ := (p.map fun t => evalTerm t x y z).sum

def coefficientNorm (p : List IntTerm) : ℝ := (p.map fun t => |(t.coeff : ℝ)|).sum

theorem abs_evalTerm_le (s : IntTerm) {x y z : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |evalTerm s x y z| ≤ |(s.coeff : ℝ)| := by
  have hx' : |x| ^ s.i ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  have hy' : |y| ^ s.j ≤ 1 := pow_le_one₀ (abs_nonneg _) hy
  have hz' : |z| ^ s.k ≤ 1 := pow_le_one₀ (abs_nonneg _) hz
  have h1 := mul_le_mul_of_nonneg_left hx' (abs_nonneg (s.coeff : ℝ))
  have h2 := mul_le_mul h1 hy' (pow_nonneg (abs_nonneg _) _) (mul_nonneg (abs_nonneg (s.coeff : ℝ)) zero_le_one)
  have h3 := mul_le_mul h2 hz' (pow_nonneg (abs_nonneg _) _)
    (mul_nonneg (mul_nonneg (abs_nonneg (s.coeff : ℝ)) zero_le_one) zero_le_one)
  simpa [evalTerm, abs_mul, abs_pow] using h3

/-- The exact L1 coefficient bound on the entire normalized cube. -/
theorem abs_evalPoly_le (p : List IntTerm) {x y z : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |evalPoly p x y z| ≤ coefficientNorm p := by
  induction p with
  | nil => simp [evalPoly, coefficientNorm]
  | cons t p ih =>
    simp only [evalPoly, coefficientNorm, List.map_cons, List.sum_cons] at ih ⊢
    exact (abs_add_le _ _).trans (add_le_add (abs_evalTerm_le t hx hy hz) ih)

theorem evalPoly_scaled_bound (p : List IntTerm) {x y z d cap : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hd : 0 < d)
    (hcap : coefficientNorm p ≤ cap * d) : |evalPoly p x y z / d| ≤ cap := by
  rw [abs_div, abs_of_pos hd]
  exact (div_le_iff₀ hd).2 ((abs_evalPoly_le p hx hy hz).trans hcap)

open scoped unitInterval BigOperators

/-- Convexity of the univariate Bernstein basis. -/
theorem bernstein_range {n : ℕ} (c : Fin (n + 1) → ℝ) (x : I) {L U : ℝ}
    (hL : ∀ i, L ≤ c i) (hU : ∀ i, c i ≤ U) :
    L ≤ (∑ i : Fin (n + 1), c i * bernstein n i x) ∧
      (∑ i : Fin (n + 1), c i * bernstein n i x) ≤ U := by
  constructor
  · calc
      L = L * (∑ i : Fin (n + 1), bernstein n i x) := by rw [bernstein.probability, mul_one]
      _ = ∑ i : Fin (n + 1), L * bernstein n i x := by rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin (n + 1), c i * bernstein n i x :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hL i) bernstein_nonneg
  · calc
      (∑ i : Fin (n + 1), c i * bernstein n i x) ≤ ∑ i : Fin (n + 1), U * bernstein n i x :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hU i) bernstein_nonneg
      _ = U * (∑ i : Fin (n + 1), bernstein n i x) := by rw [Finset.mul_sum]
      _ = U := by rw [bernstein.probability, mul_one]

def tensorBernstein {a b c : ℕ} (coef : Fin (a + 1) → Fin (b + 1) → Fin (c + 1) → ℝ)
    (x y z : I) : ℝ :=
  ∑ i : Fin (a + 1), (∑ j : Fin (b + 1),
    (∑ k : Fin (c + 1), coef i j k * bernstein c k z) * bernstein b j y) * bernstein a i x

/-- The exact tensor Bernstein coefficient range principle (all cube faces
and boundaries included). -/
theorem tensorBernstein_range {a b c : ℕ}
    (coef : Fin (a + 1) → Fin (b + 1) → Fin (c + 1) → ℝ) (x y z : I) {L U : ℝ}
    (hL : ∀ i j k, L ≤ coef i j k) (hU : ∀ i j k, coef i j k ≤ U) :
    L ≤ tensorBernstein coef x y z ∧ tensorBernstein coef x y z ≤ U := by
  have hz : ∀ i j, L ≤ (∑ k : Fin (c + 1), coef i j k * bernstein c k z) ∧
      (∑ k : Fin (c + 1), coef i j k * bernstein c k z) ≤ U := fun i j =>
        bernstein_range (coef i j) z (hL i j) (hU i j)
  have hy : ∀ i, L ≤ (∑ j : Fin (b + 1),
      (∑ k : Fin (c + 1), coef i j k * bernstein c k z) * bernstein b j y) ∧
      (∑ j : Fin (b + 1), (∑ k : Fin (c + 1), coef i j k * bernstein c k z) * bernstein b j y) ≤ U := fun i =>
        bernstein_range (fun j => ∑ k : Fin (c + 1), coef i j k * bernstein c k z) y
          (fun j => (hz i j).1) (fun j => (hz i j).2)
  exact bernstein_range (fun i => ∑ j : Fin (b + 1),
    (∑ k : Fin (c + 1), coef i j k * bernstein c k z) * bernstein b j y) x
      (fun i => (hy i).1) (fun i => (hy i).2)

def candLower : ℝ := 61218761687267 / 62500000000000
def cLower : ℝ := 979 / 1000
def pMax : ℝ := 779792246614647 / 1000000000000000
def zMax : ℝ := 298948683608129 / 1000000000000000
def wMax : ℝ := 69913476565359 / 500000000000000
def d0Max : ℝ := 4849961891 / 1000000000000000
def d1Max : ℝ := 2312324431 / 100000000000000
def d2Max : ℝ := 894610229 / 15625000000000
def d3Max : ℝ := 19372158089 / 62500000000000
def uErr : ℝ := 4951466019 / 1000000000000000
def pErr : ℝ := 10146423803 / 250000000000000
def zErr : ℝ := 376500174673 / 1000000000000000

/-- All rational recursive error inequalities, including the lower
denominator transfer, for the stronger m=1/2 exact certificate. -/
theorem sensitivity_recurrence_exact :
    0 < candLower ∧ 0 < cLower ∧ cLower ≤ candLower - uErr ∧
    d0Max / candLower ≤ uErr ∧
    d1Max / cLower ^ 2 + 4 * uErr * pMax / cLower ^ 3 ≤ pErr ∧
    d2Max / cLower ^ 3 + 4 * uErr * zMax / cLower ^ 3 +
      4 * (2 * pMax + pErr) * pErr / cLower ^ 3 + 12 * pMax ^ 2 * uErr / cLower ^ 4 ≤ zErr ∧
    d3Max / cLower ^ 4 + 4 * uErr * wMax / cLower ^ 3 +
      12 * (pErr * (zMax + zErr) + pMax * zErr) / cLower ^ 3 + 36 * pMax * zMax * uErr / cLower ^ 4 +
      12 * (3 * pMax ^ 2 + 3 * pMax * pErr + pErr ^ 2) * pErr / cLower ^ 4 +
      48 * pMax ^ 3 * uErr / cLower ^ 5 ≤ wErrorCert := by
  norm_num [candLower, cLower, pMax, zMax, wMax, d0Max, d1Max, d2Max, d3Max, uErr, pErr, zErr, wErrorCert]

#print axioms abs_evalPoly_le
#print axioms tensorBernstein_range
#print axioms sensitivity_recurrence_exact

end UnimodalityWeak
