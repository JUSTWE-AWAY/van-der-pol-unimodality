module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Polynomial enclosure via the *scaled* Bernstein coefficients used by
both exact scalar shooting checkers. These are numerator coefficients, so
an integer power polynomial can be checked without performing divisions. -/

@[expose] public section

open Nat Finset
open scoped BigOperators

namespace OdaniCompact

noncomputable def powerEval (n : ℕ) (a : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ j ∈ range (n+1), a j * z^j

/-- Numerator of the normalized degree-n Bernstein coefficient; equivalently
the coefficient in the unnormalized basis `z^k*(1-z)^(n-k)`. -/
noncomputable def scaledBernstein (n : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), a j * ((n-j).choose (k-j) : ℝ)

/-- Expand a single monomial by multiplying by `(z+(1-z))^(n-j)`. -/
theorem monomial_bernstein (n j : ℕ) (hj : j ≤ n) (z : ℝ) :
    (∑ k ∈ Ico j (n+1), ((n-j).choose (k-j) : ℝ) * z^k * (1-z)^(n-k)) = z^j := by
  rw [sum_Ico_eq_sum_range]
  have hlen : n+1-j = n-j+1 := by omega
  rw [hlen]
  calc
    _ = z^j * (∑ k ∈ range (n-j+1), z^k*(1-z)^(n-j-k)*((n-j).choose k : ℝ)) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro k _
      have hsub₁ : j+k-j = k := by omega
      have hsub₂ : n-(j+k) = n-j-k := by omega
      rw [hsub₁,hsub₂,pow_add]
      ring
    _ = z^j * (z+(1-z))^(n-j) := by rw [← add_pow]
    _ = z^j := by rw [show z+(1-z)=1 by ring]; simp

/-- The exact power-to-Bernstein transformation used in the verifier. -/
theorem power_eq_scaledBernstein (n : ℕ) (a : ℕ → ℝ) (z : ℝ) :
    powerEval n a z = ∑ k ∈ range (n+1), scaledBernstein n a k * z^k*(1-z)^(n-k) := by
  symm
  calc
    _ = ∑ k ∈ range (n+1), ∑ j ∈ range (k+1),
        a j * ((n-j).choose (k-j) : ℝ) * z^k*(1-z)^(n-k) := by
      apply sum_congr rfl
      intro k _
      unfold scaledBernstein
      rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ j ∈ range (n+1), ∑ k ∈ Ico j (n+1),
        a j * ((n-j).choose (k-j) : ℝ) * z^k*(1-z)^(n-k) := by
      simpa only [Nat.Ico_zero_eq_range] using
        (Finset.sum_Ico_Ico_comm 0 (n+1) (fun j k =>
          a j * ((n-j).choose (k-j) : ℝ) * z^k*(1-z)^(n-k))).symm
    _ = powerEval n a z := by
      unfold powerEval
      apply sum_congr rfl
      intro j hj
      have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [← monomial_bernstein n j hjn z, Finset.mul_sum]
      apply sum_congr rfl
      intro k _
      ring

/-- A scaled Bernstein sign certificate proves the sign throughout [0,1],
including its endpoints. The degree may exceed the true power degree by
padding zero coefficients. -/
theorem power_nonneg_of_scaledBernstein_nonneg {n : ℕ} {a : ℕ → ℝ} {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hn : ∀ k ∈ range (n+1), 0 ≤ scaledBernstein n a k) : 0 ≤ powerEval n a z := by
  rw [power_eq_scaledBernstein]
  apply sum_nonneg
  intro k hk
  exact mul_nonneg (mul_nonneg (hn k hk) (pow_nonneg hz _))
    (pow_nonneg (sub_nonneg.mpr hz1) _)

theorem power_nonpos_of_scaledBernstein_nonpos {n : ℕ} {a : ℕ → ℝ} {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hn : ∀ k ∈ range (n+1), scaledBernstein n a k ≤ 0) : powerEval n a z ≤ 0 := by
  rw [power_eq_scaledBernstein]
  apply sum_nonpos
  intro k hk
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (hn k hk) (pow_nonneg hz _))
    (pow_nonneg (sub_nonneg.mpr hz1) _)

theorem power_pos_of_scaledBernstein_pos {n : ℕ} {a : ℕ → ℝ} {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hn : ∀ k ∈ range (n+1), 0 < scaledBernstein n a k) : 0 < powerEval n a z := by
  rw [power_eq_scaledBernstein]
  apply sum_pos'
  · intro k hk
    exact mul_nonneg (mul_nonneg (hn k hk).le (pow_nonneg hz _))
      (pow_nonneg (sub_nonneg.mpr hz1) _)
  · by_cases hlt : z < 1
    · have hk : 0 ∈ range (n+1) := by simp
      refine ⟨0, hk, ?_⟩
      simpa only [pow_zero, mul_one, Nat.sub_zero] using
        mul_pos (hn 0 hk) (pow_pos (sub_pos.mpr hlt) n)
    · have heq : z = 1 := le_antisymm hz1 (le_of_not_gt hlt)
      subst z
      have hk : n ∈ range (n+1) := by simp
      exact ⟨n, hk, by simpa using hn n hk⟩

/-- The executable integer numerator used by the finite checker. -/
def scaledBernsteinInt (n : ℕ) (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ range (k+1), a j * ((n-j).choose (k-j) : ℤ)

theorem cast_scaledBernsteinInt (n : ℕ) (a : ℕ → ℤ) (k : ℕ) :
    (scaledBernsteinInt n a k : ℝ) = scaledBernstein n (fun j => (a j : ℝ)) k := by
  simp [scaledBernsteinInt,scaledBernstein,Int.cast_sum,Int.cast_mul]

theorem power_nonneg_of_integer_check {n : ℕ} {a : ℕ → ℤ} {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hn : ∀ k ∈ range (n+1), 0 ≤ scaledBernsteinInt n a k) :
    0 ≤ powerEval n (fun j => (a j : ℝ)) z := by
  apply power_nonneg_of_scaledBernstein_nonneg hz hz1
  intro k hk
  rw [← cast_scaledBernsteinInt]
  exact Int.cast_nonneg (hn k hk)

theorem power_nonpos_of_integer_check {n : ℕ} {a : ℕ → ℤ} {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hn : ∀ k ∈ range (n+1), scaledBernsteinInt n a k ≤ 0) :
    powerEval n (fun j => (a j : ℝ)) z ≤ 0 := by
  apply power_nonpos_of_scaledBernstein_nonpos hz hz1
  intro k hk
  rw [← cast_scaledBernsteinInt]
  exact Int.cast_nonpos.mpr (hn k hk)

theorem power_pos_of_integer_check {n : ℕ} {a : ℕ → ℤ} {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hn : ∀ k ∈ range (n+1), 0 < scaledBernsteinInt n a k) :
    0 < powerEval n (fun j => (a j : ℝ)) z := by
  apply power_pos_of_scaledBernstein_pos hz hz1
  intro k hk
  rw [← cast_scaledBernsteinInt]
  exact Int.cast_pos.mpr (hn k hk)

theorem bernstein_partition (n : ℕ) (z : ℝ) :
    (∑ k ∈ range (n+1), (n.choose k : ℝ) * z^k * (1-z)^(n-k)) = 1 := by
  simpa only [Nat.Ico_zero_eq_range, Nat.sub_zero, pow_zero] using
    monomial_bernstein n 0 (Nat.zero_le n) z

private theorem bernstein_constant (n : ℕ) (z c : ℝ) :
    (∑ k ∈ range (n+1), (c*(n.choose k : ℝ))*z^k*(1-z)^(n-k)) = c := by
  calc
    _ = c*(∑ k ∈ range (n+1), (n.choose k : ℝ)*z^k*(1-z)^(n-k)) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ = c := by rw [bernstein_partition,mul_one]

/-- Convex-hull range enclosure formulated directly with the scaled integer
numerator coefficients. This also gives an absolute residual bound by
taking `L=-C` and `U=C`. -/
theorem power_bounds_of_scaledBernstein {n : ℕ} {a : ℕ → ℝ} {z L U : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hL : ∀ k ∈ range (n+1), L*(n.choose k : ℝ) ≤ scaledBernstein n a k)
    (hU : ∀ k ∈ range (n+1), scaledBernstein n a k ≤ U*(n.choose k : ℝ)) :
    L ≤ powerEval n a z ∧ powerEval n a z ≤ U := by
  rw [power_eq_scaledBernstein]
  constructor
  · rw [← bernstein_constant n z L]
    apply sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hL k hk) (pow_nonneg hz _))
      (pow_nonneg (sub_nonneg.mpr hz1) _)
  · rw [← bernstein_constant n z U]
    apply sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hU k hk) (pow_nonneg hz _))
      (pow_nonneg (sub_nonneg.mpr hz1) _)

/-- A coefficient affine in the parameter need only be checked at the two
ends of a closed parameter interval. -/
theorem affine_nonneg_of_endpoints {l r x a b : ℝ}
    (hl : l ≤ x) (hr : x ≤ r)
    (hL : 0 ≤ a+l*b) (hR : 0 ≤ a+r*b) : 0 ≤ a+x*b := by
  by_cases hb : 0 ≤ b
  · exact hL.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl hb))
  · exact hR.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right hr (le_of_lt (lt_of_not_ge hb))))

theorem affine_nonpos_of_endpoints {l r x a b : ℝ}
    (hl : l ≤ x) (hr : x ≤ r)
    (hL : a+l*b ≤ 0) (hR : a+r*b ≤ 0) : a+x*b ≤ 0 := by
  by_cases hb : 0 ≤ b
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr hb)).trans hR
  · exact (add_le_add le_rfl (mul_le_mul_of_nonpos_right hl (le_of_lt (lt_of_not_ge hb)))).trans hL

theorem scaledBernstein_affine (n k : ℕ) (a b : ℕ → ℝ) (x : ℝ) :
    scaledBernstein n (fun j => a j+x*b j) k =
      scaledBernstein n a k + x*scaledBernstein n b k := by
  unfold scaledBernstein
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

/-- Endpoint checks of an affine-in-parameter polynomial certify its sign
for the whole real parameter interval and the entire unit time segment. -/
theorem affine_power_nonneg_of_two_scaled_checks {n : ℕ} {a b : ℕ → ℝ} {l r x z : ℝ}
    (hl : l ≤ x) (hr : x ≤ r) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hL : ∀ k ∈ range (n+1), 0 ≤ scaledBernstein n (fun j => a j+l*b j) k)
    (hR : ∀ k ∈ range (n+1), 0 ≤ scaledBernstein n (fun j => a j+r*b j) k) :
    0 ≤ powerEval n (fun j => a j+x*b j) z := by
  apply power_nonneg_of_scaledBernstein_nonneg hz hz1
  intro k hk
  rw [scaledBernstein_affine]
  exact affine_nonneg_of_endpoints hl hr (by simpa [scaledBernstein_affine] using hL k hk)
    (by simpa [scaledBernstein_affine] using hR k hk)

theorem affine_power_nonpos_of_two_scaled_checks {n : ℕ} {a b : ℕ → ℝ} {l r x z : ℝ}
    (hl : l ≤ x) (hr : x ≤ r) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hL : ∀ k ∈ range (n+1), scaledBernstein n (fun j => a j+l*b j) k ≤ 0)
    (hR : ∀ k ∈ range (n+1), scaledBernstein n (fun j => a j+r*b j) k ≤ 0) :
    powerEval n (fun j => a j+x*b j) z ≤ 0 := by
  apply power_nonpos_of_scaledBernstein_nonpos hz hz1
  intro k hk
  rw [scaledBernstein_affine]
  exact affine_nonpos_of_endpoints hl hr (by simpa [scaledBernstein_affine] using hL k hk)
    (by simpa [scaledBernstein_affine] using hR k hk)

end OdaniCompact

#print axioms OdaniCompact.power_eq_scaledBernstein
#print axioms OdaniCompact.power_nonneg_of_scaledBernstein_nonneg
#print axioms OdaniCompact.power_nonpos_of_scaledBernstein_nonpos
#print axioms OdaniCompact.power_pos_of_scaledBernstein_pos
#print axioms OdaniCompact.power_nonneg_of_integer_check
#print axioms OdaniCompact.power_nonpos_of_integer_check
#print axioms OdaniCompact.power_pos_of_integer_check
#print axioms OdaniCompact.power_bounds_of_scaledBernstein
#print axioms OdaniCompact.affine_nonneg_of_endpoints
#print axioms OdaniCompact.affine_power_nonneg_of_two_scaled_checks
#print axioms OdaniCompact.affine_power_nonpos_of_two_scaled_checks
