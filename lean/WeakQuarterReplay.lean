import WeakQuarterRanges
import WeakTensorCalculus
import WeakCertificateReplay
import Mathlib.Tactic.IntervalCases

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace UnimodalityKernel

def weakCellAt (j : ℕ) : CellData := (weakCertificateCells[j]?).getD cell0

def weakField (c : CellData) (o : Fin 4) : Tensor := ![c.u,c.p,c.z,c.w] o

theorem weakCellAt_index {j : ℕ} (hj : j<8) : (weakCellAt j).index=j := by
  interval_cases j <;> rfl

theorem weakCellAt_mem {j : ℕ} (hj : j<8) : weakCellAt j∈weakCertificateCells := by
  interval_cases j <;> simp [weakCellAt,weakCertificateCells]

theorem weakCellAt_residual {j : ℕ} (hj : j<8) (o : Fin 4) :
    residualPass o.val (weakCellAt j)=true := by
  have h := List.all_eq_true.mp weakCertificateCells_ok (weakCellAt j) (weakCellAt_mem hj)
  simp only [allWeakChecks,Bool.and_eq_true] at h
  fin_cases o
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

theorem weakCellAt_shape {j : ℕ} (hj : j<8) : cellShape (weakCellAt j)=true := by
  have h := weakCellAt_residual hj 0
  simp only [residualPass,Bool.and_eq_true] at h
  exact h.1

/-- Recheck the weak polynomials on the damping range used by the final
argument, with weighted absolute sums and the ordinary Lean kernel. -/
theorem weakCellAt_quarter {j : ℕ} (hj : j<8) : candidateQuarterPass (weakCellAt j)=true := by
  interval_cases j <;> decide +kernel

theorem weakCellAt_seam {j : ℕ} (hj : j<7) (o : Fin 4) :
    integerTimeSlice 1 (weakField (weakCellAt j) o) =
      integerTimeSlice (-1) (weakField (weakCellAt (j+1)) o) := by
  interval_cases j <;> fin_cases o <;> decide +kernel

theorem weakCellAt_endpoint : endpointQuarterPass (weakCellAt 7)=true := by
  decide +kernel

#print axioms weakCellAt_residual
#print axioms weakCellAt_quarter
#print axioms weakCellAt_seam
#print axioms weakCellAt_endpoint

end UnimodalityKernel
