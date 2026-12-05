import SensitivityKernelReplay
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The centered divide-and-conquer digit decoder computes the exact sum
of absolute integer coefficients, provided the usual no-carry bound holds.
This theorem is separate from the finite candidate data replay. -/

namespace UnimodalityKernel

def encodeDigits (B : Int) : List Int → Int
  | [] => 0
  | a :: tail => a + B * encodeDigits B tail

theorem encodeDigits_append (B : Int) (l r : List Int) :
    encodeDigits B (l ++ r) = encodeDigits B l + B ^ l.length * encodeDigits B r := by
  induction l with
  | nil => simp [encodeDigits]
  | cons a l ih =>
    simp only [List.cons_append, encodeDigits, List.length_cons, ih, pow_succ]
    ring

theorem encodeDigits_bound {B : Int} (hB : 1 ≤ B) (xs : List Int)
    (hcoeff : ∀ z ∈ xs, 2 * |z| ≤ B - 1) :
    2 * |encodeDigits B xs| ≤ B ^ xs.length - 1 := by
  induction xs with
  | nil => simp [encodeDigits]
  | cons a tail ih =>
    have hB0 : 0 ≤ B := le_trans (by norm_num) hB
    have ha := hcoeff a (by simp)
    have ht := ih (fun z hz => hcoeff z (by simp [hz]))
    have htri : |a + B * encodeDigits B tail| ≤ |a| + B * |encodeDigits B tail| := by
      simpa [abs_mul, abs_of_nonneg hB0] using abs_add_le a (B * encodeDigits B tail)
    calc
      2 * |encodeDigits B (a :: tail)| ≤ 2 * (|a| + B * |encodeDigits B tail|) :=
        mul_le_mul_of_nonneg_left htri (by norm_num)
      _ = 2 * |a| + B * (2 * |encodeDigits B tail|) := by ring
      _ ≤ (B - 1) + B * (B ^ tail.length - 1) := add_le_add ha (mul_le_mul_of_nonneg_left ht hB0)
      _ = B ^ (a :: tail).length - 1 := by simp only [List.length_cons, pow_succ]; ring

theorem encodeDigits_strong_bound {B : Int} (hB : 2 ≤ B) (xs : List Int)
    (hne : xs ≠ []) (hcoeff : ∀ z ∈ xs, 2 * |z| ≤ B - 2) :
    2 * |encodeDigits B xs| ≤ B ^ xs.length - 2 := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons a tail =>
    have hB0 : 0 ≤ B := le_trans (by norm_num) hB
    have ha := hcoeff a (by simp)
    have ht := encodeDigits_bound (by omega : 1 ≤ B) tail (fun z hz => by
      have h := hcoeff z (by simp [hz])
      omega)
    have htri : |a + B * encodeDigits B tail| ≤ |a| + B * |encodeDigits B tail| := by
      simpa [abs_mul, abs_of_nonneg hB0] using abs_add_le a (B * encodeDigits B tail)
    calc
      2 * |encodeDigits B (a :: tail)| ≤ 2 * (|a| + B * |encodeDigits B tail|) :=
        mul_le_mul_of_nonneg_left htri (by norm_num)
      _ = 2 * |a| + B * (2 * |encodeDigits B tail|) := by ring
      _ ≤ (B - 2) + B * (B ^ tail.length - 1) := add_le_add ha (mul_le_mul_of_nonneg_left ht hB0)
      _ = B ^ (a :: tail).length - 2 := by simp only [List.length_cons, pow_succ]; ring

def centeredLow (d z : Int) : Int :=
  let r := z % d
  if d / 2 ≤ r then r - d else r

/-- The centered remainder is exactly the signed lower block, not merely a
congruence, when it has the strict two-unit half-base margin. -/
theorem centeredLow_split {d l h : Int} (hd : 0 < d) (hl : 2 * |l| ≤ d - 2) :
    centeredLow d (l + d * h) = l := by
  unfold centeredLow
  rw [Int.add_mul_emod_self_left]
  by_cases hnon : 0 ≤ l
  · rw [abs_of_nonneg hnon] at hl
    have hld : l < d := by omega
    rw [Int.emod_eq_of_lt hnon hld]
    simp [show ¬d / 2 ≤ l by omega]
  · have hn : l < 0 := lt_of_not_ge hnon
    rw [abs_of_neg hn] at hl
    have hmod : l % d = l + d := by
      rw [← Int.add_emod_right l d]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    simp [show d / 2 ≤ l + d by omega]

theorem centeredHigh_split {d l h : Int} (hd : 0 < d) (hl : 2 * |l| ≤ d - 2) :
    (l + d * h - centeredLow d (l + d * h)) / d = h := by
  rw [centeredLow_split hd hl]
  have heq : l + d * h - l = d * h := by ring
  rw [heq, Int.mul_ediv_cancel_left h hd.ne']

theorem splitPowers_succ (B : Int) (n : Nat) :
    splitPowers B (n + 1) = B ^ ((2 : Nat) ^ n) :: splitPowers B n := by
  simp [splitPowers, List.range_succ]

/-- The actual divide-and-conquer routine in SensitivityKernelReplay returns
the exact L1 sum of signed coefficients, including zero padding. -/
theorem balancedTreeL1_correct {B : Int} (hB : 2 ≤ B) (level : Nat) (xs : List Int)
    (hlen : xs.length = (2 : Nat) ^ level)
    (hcoeff : ∀ z ∈ xs, 2 * |z| ≤ B - 2) :
    balancedTreeL1 (splitPowers B level) (encodeDigits B xs) = (xs.map Int.natAbs).sum := by
  induction level generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hlen
    | cons a tail =>
      have ht : tail = [] := by simpa using hlen
      subst tail
      simp [splitPowers, balancedTreeL1, encodeDigits]
  | succ n ih =>
    let k : Nat := (2 : Nat) ^ n
    let l : List Int := xs.take k
    let r : List Int := xs.drop k
    have hk : 0 < k := by simp [k]
    have hlen' : xs.length = k + k := by simpa [k, pow_succ, mul_two] using hlen
    have hll : l.length = k := by
      unfold l
      rw [List.length_take, min_eq_left (by omega : k ≤ xs.length)]
    have hrr : r.length = k := by
      unfold r
      rw [List.length_drop]
      omega
    have hlne : l ≠ [] := by
      intro he
      rw [he] at hll
      simp at hll
      omega
    have hlc : ∀ z ∈ l, 2 * |z| ≤ B - 2 := fun z hz => hcoeff z (List.mem_of_mem_take hz)
    have hrc : ∀ z ∈ r, 2 * |z| ≤ B - 2 := fun z hz => hcoeff z (List.mem_of_mem_drop hz)
    have happ : l ++ r = xs := List.take_append_drop k xs
    have henc : encodeDigits B xs = encodeDigits B l + B ^ k * encodeDigits B r := by
      rw [← happ, encodeDigits_append, hll]
    have hlow := encodeDigits_strong_bound hB l hlne hlc
    rw [hll] at hlow
    have hd : 0 < B ^ k := pow_pos (by omega) _
    have hcl := centeredLow_split (h := encodeDigits B r) hd hlow
    have hch := centeredHigh_split (h := encodeDigits B r) hd hlow
    rw [hcl] at hch
    calc
      balancedTreeL1 (splitPowers B (n + 1)) (encodeDigits B xs) =
          balancedTreeL1 (splitPowers B n) (encodeDigits B l) +
          balancedTreeL1 (splitPowers B n) (encodeDigits B r) := by
        rw [splitPowers_succ, henc]
        change balancedTreeL1 (splitPowers B n)
          (centeredLow (B ^ k) (encodeDigits B l + B ^ k * encodeDigits B r)) +
          balancedTreeL1 (splitPowers B n)
            ((encodeDigits B l + B ^ k * encodeDigits B r -
              centeredLow (B ^ k) (encodeDigits B l + B ^ k * encodeDigits B r)) / (B ^ k)) = _
        rw [hcl, hch]
      _ = (l.map Int.natAbs).sum + (r.map Int.natAbs).sum := by
        rw [ih l hll hlc, ih r hrr hrc]
      _ = (xs.map Int.natAbs).sum := by rw [← List.sum_append, ← List.map_append, happ]

#print axioms centeredLow_split
#print axioms balancedTreeL1_correct

end UnimodalityKernel
