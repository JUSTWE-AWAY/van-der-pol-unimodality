module

public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace OdaniUnimodal.Replay.CompactDigits

def encodeDigits (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::rest => a+B*encodeDigits B rest

def centeredLow (d z : ℤ) : ℤ :=
  let r := z%d
  if d/2≤r then r-d else r

/-- Signed coefficient recovery with a two-unit margin in twice the
absolute value. This is the low-digit case of the weak certificate decoder. -/
theorem centeredLow_split {d l h : ℤ} (hd : 0<d) (hl : 2 * |l|≤d-2) :
    centeredLow d (l+d*h)=l := by
  unfold centeredLow
  rw [Int.add_mul_emod_self_left]
  by_cases hnon : 0≤l
  · rw [abs_of_nonneg hnon] at hl
    have hld : l<d := by omega
    rw [Int.emod_eq_of_lt hnon hld]
    simp [show ¬d/2≤l by omega]
  · have hn : l<0 := lt_of_not_ge hnon
    rw [abs_of_neg hn] at hl
    have hmod : l%d=l+d := by
      rw [← Int.add_emod_right l d]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    simp [show d/2≤l+d by omega]

theorem centeredHigh_split {d l h : ℤ} (hd : 0<d) (hl : 2 * |l|≤d-2) :
    (l+d*h-centeredLow d (l+d*h))/d=h := by
  rw [centeredLow_split hd hl]
  have heq : l+d*h-l=d*h := by ring
  rw [heq,Int.mul_ediv_cancel_left h hd.ne']

end OdaniUnimodal.Replay.CompactDigits
