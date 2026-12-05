import SensitivityKernelCell0_v2
import SensitivityKernelCell1
import SensitivityKernelCell2
import SensitivityKernelCell3
import SensitivityKernelCell4
import SensitivityKernelCell5
import SensitivityKernelCell6
import SensitivityKernelCell7

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace UnimodalityKernel

def weakCertificateCells : List CellData := [cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7]

def weakCertificateSeams : List (CellData × CellData) := [(cell0,cell1), (cell1,cell2), (cell2,cell3), (cell3,cell4), (cell4,cell5), (cell5,cell6), (cell6,cell7)]

def allWeakChecks (c : CellData) : Bool :=
  candidatePass c && residualPass 0 c && residualPass 1 c &&
    residualPass 2 c && residualPass 3 c

/-- Sum of the previously checked range and residual facts, with no replay of
the expensive coefficient multiplications during this aggregation. -/
theorem weakCertificateCells_ok : weakCertificateCells.all allWeakChecks = true := by
  simp only [weakCertificateCells, allWeakChecks, List.all_cons, List.all_nil,
    cell0_candidate,
    cell0_residual0,
    cell0_residual1,
    cell0_residual2,
    cell0_residual3,
    cell1_candidate,
    cell1_residual0,
    cell1_residual1,
    cell1_residual2,
    cell1_residual3,
    cell2_candidate,
    cell2_residual0,
    cell2_residual1,
    cell2_residual2,
    cell2_residual3,
    cell3_candidate,
    cell3_residual0,
    cell3_residual1,
    cell3_residual2,
    cell3_residual3,
    cell4_candidate,
    cell4_residual0,
    cell4_residual1,
    cell4_residual2,
    cell4_residual3,
    cell5_candidate,
    cell5_residual0,
    cell5_residual1,
    cell5_residual2,
    cell5_residual3,
    cell6_candidate,
    cell6_residual0,
    cell6_residual1,
    cell6_residual2,
    cell6_residual3,
    cell7_candidate,
    cell7_residual0,
    cell7_residual1,
    cell7_residual2,
    cell7_residual3, Bool.and_self]

theorem weakCertificateSeams_ok :
    (weakCertificateSeams.all fun p => seamPass p.1 p.2) = true := by
  decide +kernel

theorem weakCertificateTime_ok :
    (weakCertificateCells.map CellData.index) = List.range 8 := by
  decide +kernel

theorem weakCertificateEndpoint_ok : endpointPass cell7 = true := endpoint7

#print axioms weakCertificateCells_ok
#print axioms weakCertificateSeams_ok
#print axioms weakCertificateTime_ok
#print axioms weakCertificateEndpoint_ok

end UnimodalityKernel
