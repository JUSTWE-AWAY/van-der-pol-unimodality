module

public import PolyEvaluation
import Mathlib.Tactic.Positivity

@[expose] public section

open Finset

namespace OdaniUnimodal.Replay

private def weightRow (n k : ℕ) : Poly :=
  (List.range (k+1)).map fun j => Int.ofNat (chooseFact (n-j) (k-j))

private theorem row_mem {n k : ℕ} (hk : k ∈ range (n+1)) :
    weightRow n k ∈ rowsSpec n :=
  List.mem_map.mpr ⟨k, List.mem_range.mpr (Finset.mem_range.mp hk), rfl⟩

theorem rowsSpec_length (n : ℕ) : (rowsSpec n).length = n+1 := by
  simp [rowsSpec]

private theorem dot_weightRow (n k : ℕ) (p : Poly) :
    dot (weightRow n k) p = OdaniCompact.scaledBernsteinInt n (coeff p) k := by
  rw [dot_eq_sum_range]
  simp only [weightRow, List.length_map, List.length_range, OdaniCompact.scaledBernsteinInt]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_comm]
  congr 1
  simp [coeff, Finset.mem_range.mp hj, chooseFact_eq]

private theorem bernstein_mem {n k : ℕ} {p : Poly} (hk : k ∈ range (n+1)) :
    OdaniCompact.scaledBernsteinInt n (coeff p) k ∈ applyWeights (rowsSpec n) p :=
  List.mem_map.mpr ⟨weightRow n k, row_mem hk, dot_weightRow n k p⟩

theorem evalPoly_nonneg_of_weights {n : ℕ} {p : Poly} {z : ℝ}
    (hlen : p.length ≤ n+1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (h : ∀ w ∈ applyWeights (rowsSpec n) p, 0 ≤ w) :
    0 ≤ evalPoly p z := by
  rw [eval_eq_sum_range _ _ hlen]
  exact OdaniCompact.power_nonneg_of_integer_check hz hz1
    (fun k hk => h _ (bernstein_mem hk))

theorem evalPoly_nonpos_of_weights {n : ℕ} {p : Poly} {z : ℝ}
    (hlen : p.length ≤ n+1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (h : ∀ w ∈ applyWeights (rowsSpec n) p, w ≤ 0) :
    evalPoly p z ≤ 0 := by
  rw [eval_eq_sum_range _ _ hlen]
  exact OdaniCompact.power_nonpos_of_integer_check hz hz1
    (fun k hk => h _ (bernstein_mem hk))

theorem evalPoly_pos_of_weights {n : ℕ} {p : Poly} {z : ℝ}
    (hlen : p.length ≤ n+1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (h : ∀ w ∈ applyWeights (rowsSpec n) p, 0 < w) :
    0 < evalPoly p z := by
  rw [eval_eq_sum_range _ _ hlen]
  exact OdaniCompact.power_pos_of_integer_check hz hz1
    (fun k hk => h _ (bernstein_mem hk))

private theorem sum_min_nonpos (p : Poly) : (p.map (min 0)).sum ≤ 0 := by
  induction p with
  | nil => decide
  | cons a p ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonpos (min_le_left _ _) ih

private theorem eval_ge_sum_min (p : Poly) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (((p.map (min 0)).sum : ℤ) : ℝ) ≤ evalPoly p z := by
  induction p with
  | nil => simp [evalPoly]
  | cons a p ih =>
    simp only [List.map_cons, List.sum_cons, evalPoly, Int.cast_add]
    have ha : ((min 0 a : ℤ) : ℝ) ≤ a := Int.cast_le.mpr (min_le_right _ _)
    have hs : (((p.map (min 0)).sum : ℤ) : ℝ) ≤ 0 :=
      Int.cast_nonpos.mpr (sum_min_nonpos p)
    have hm := mul_le_mul_of_nonpos_right hz1 hs
    rw [one_mul] at hm
    exact add_le_add ha (hm.trans (mul_le_mul_of_nonneg_left ih hz))

theorem positive_sound {p : Poly} {z : ℝ} (hlen : p.length ≤ 9) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (h : positive p = true) : 0 < evalPoly p z := by
  unfold positive at h
  rw [Bool.or_eq_true_iff] at h
  rcases h with h | h
  · have hb := of_decide_eq_true h
    cases p with
    | nil => simp at hb
    | cons a p =>
      simp only [List.headD_cons, List.tail_cons] at hb
      rw [evalPoly]
      have hs : (((p.map (min 0)).sum : ℤ) : ℝ) ≤ 0 :=
        Int.cast_nonpos.mpr (sum_min_nonpos p)
      have hm := mul_le_mul_of_nonpos_right hz1 hs
      rw [one_mul] at hm
      have hp := hm.trans (mul_le_mul_of_nonneg_left (eval_ge_sum_min p hz hz1) hz)
      have hpos : (0:ℝ) < ((a + (p.map (min 0)).sum : ℤ) : ℝ) := Int.cast_pos.mpr hb
      rw [Int.cast_add] at hpos
      exact hpos.trans_le (add_le_add le_rfl hp)
  · rw [weights8_eq, List.all_eq_true] at h
    exact evalPoly_pos_of_weights (n := 8) hlen hz hz1 (fun c hc => of_decide_eq_true (h c hc))

theorem signed_upper_sound {n : ℕ} {p : Poly} {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (h : signed 1 (rowsSpec n) p = true) : 0 ≤ evalPoly p z := by
  simp only [signed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, one_mul,
    rowsSpec_length] at h
  exact evalPoly_nonneg_of_weights h.1 hz hz1 h.2

theorem signed_lower_sound {n : ℕ} {p : Poly} {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (h : signed (-1) (rowsSpec n) p = true) : evalPoly p z ≤ 0 := by
  simp only [signed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, neg_one_mul,
    neg_nonneg, rowsSpec_length] at h
  exact evalPoly_nonpos_of_weights h.1 hz hz1 h.2

#print axioms evalPoly_nonneg_of_weights
#print axioms positive_sound
#print axioms signed_upper_sound
#print axioms signed_lower_sound

end OdaniUnimodal.Replay
