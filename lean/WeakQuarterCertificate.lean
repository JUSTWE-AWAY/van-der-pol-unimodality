import WeakQuarterReplay
import WeakPartition

set_option Elab.async false
set_option maxHeartbeats 1400000

namespace VdPUnimodality

open Filter Set UnimodalityWeak UnimodalityKernel
open scoped Topology

noncomputable section

private def quarterPiece (o : Fin 4) (a m : ℝ) (j : ℕ) : ℝ→ℝ :=
  weakCellValue (weakField (weakCellAt j) o) j a m

private def quarterJoined (o : Fin 4) (a m : ℝ) := weakJoin (quarterPiece o a m) 7

private def quarterDefect (a m : ℝ) (o : Fin 4) :=
  weakJoin (fun j => weakCellDefect (weakCellAt j) o a m) 7

private theorem quarter_seam {j : ℕ} (hj : j<7) (o : Fin 4) (a m : ℝ) :
    quarterPiece o a m j (weakNode (j+1))=quarterPiece o a m (j+1) (weakNode (j+1)) := by
  have hl : weakX j (weakNode (j+1))=1 := by
    unfold weakX weakNode
    push_cast
    ring
  have hr : weakX (j+1) (weakNode (j+1)) = -1 := by
    unfold weakX weakNode
    ring
  let y := weakY a
  let z := weakZCoord m
  have h := congrArg (fun p => matValue p y z) (weakCellAt_seam hj o)
  rw [integerTimeSlice_eval,integerTimeSlice_eval] at h
  simp only [Int.cast_one,Int.cast_neg] at h
  unfold quarterPiece weakCellValue realCandidate
  rw [hl,hr,h]

private theorem quarter_continuous (o : Fin 4) (a m : ℝ) :
    ContinuousOn (quarterJoined o a m) (Icc 0 1) := by
  rw [← weakNode_end]
  apply weakJoin_continuous (hseam:=fun j hj => quarter_seam hj o a m)
  intro j _ t _
  exact (weakCellValue_derivative (weakField (weakCellAt j) o) j a m t).continuousAt.continuousWithinAt

private theorem quarter_bounds {a m t : ℝ} (ha : a∈Icc (2:ℝ) aUpper) (hm : |m|≤1/4)
    (ht : t∈Icc (0:ℝ) 1) :
    quarterBudget.speedLower≤quarterJoined 0 a m t ∧
    |quarterJoined 1 a m t|≤quarterBudget.firstMax ∧
    |quarterJoined 2 a m t|≤quarterBudget.secondMax ∧
    |quarterJoined 3 a m t|≤quarterBudget.thirdMax := by
  obtain ⟨j,hj,htj⟩ := weakPartition.cover t ht
  have hj' : j<8 := hj
  have h : ∀ o : Fin 4, quarterJoined o a m t=quarterPiece o a m j t :=
    fun o => weakJoin_closed _ (fun i hi => quarter_seam hi o a m) (by omega) htj
  obtain ⟨hx,hy,hz⟩ := weak_coordinates ha hm htj
  rw [h 0,h 1,h 2,h 3]
  exact candidateQuarter_sound (weakCellAt_shape hj') (weakCellAt_quarter hj') hx hy hz

private theorem quarter_defect_eq {a m t : ℝ} {j : ℕ} (hj : j<8)
    (ht : t∈Ioo (weakNode j) (weakNode (j+1))) (o : Fin 4) :
    quarterDefect a m o t=weakCellDefect (weakCellAt j) o a m t :=
  weakJoin_open _ (by omega) ht

private theorem quarter_defect_bound {a m t : ℝ} {j : ℕ} (hj : j<8)
    (ha : a∈Icc (2:ℝ) aUpper) (hm : |m|≤1/4)
    (ht : t∈Ioo (weakNode j) (weakNode (j+1))) (o : Fin 4) :
    |quarterDefect a m o t|≤weakDefectCap o := by
  rw [quarter_defect_eq hj ht]
  apply weakCellDefect_bound _ _ (weakCellAt_residual hj o) ha hm
  simpa only [weakCellAt_index hj] using Ioo_subset_Icc_self ht

private theorem quarter_derivatives {a m t : ℝ} {j : ℕ} (hj : j<8)
    (ha : a∈Icc (2:ℝ) aUpper) (hm : |m|≤1/4)
    (ht : t∈Ioo (weakNode j) (weakNode (j+1))) :
    let f := OdaniUnimodal.Replay.firstForcing (a^2) 1 t
    let u := quarterJoined 0 a m t
    let p := quarterJoined 1 a m t
    let z := quarterJoined 2 a m t
    let w := quarterJoined 3 a m t
    let d := quarterDefect a m
    HasDerivAt (quarterJoined 0 a m) (shootDrift t u+m*f+d 0 t/(t*u)) t ∧
    HasDerivAt (quarterJoined 1 a m) (linShoot t u*p+f+d 1 t/(t*u^2)) t ∧
    HasDerivAt (quarterJoined 2 a m) (linShoot t u*z+4*(1-t^2)*p^2/(t*u^3)+d 2 t/(t*u^3)) t ∧
    HasDerivAt (quarterJoined 3 a m) (linShoot t u*w+12*(1-t^2)*p*z/(t*u^3)-
      12*(1-t^2)*p^3/(t*u^4)+d 3 t/(t*u^4)) t := by
  let c := weakCellAt j
  have hi : c.index=j := weakCellAt_index hj
  have hT : t∈Icc (0:ℝ) 1 := ⟨
    ((weakPartition.bounded j hj.le).1.trans ht.1.le),
    ht.2.le.trans (weakPartition.bounded (j+1) (show j+1≤8 by omega)).2⟩
  have hp : 0<t := (weakPartition.bounded j hj.le).1.trans_lt ht.1
  have he (o : Fin 4) (s : ℝ) (hs : s∈Ioo (weakNode j) (weakNode (j+1))) :
      quarterJoined o a m s=weakCellValue (weakField c o) c.index a m s := by
    rw [hi]
    exact weakJoin_open _ (by omega) hs
  have eU : quarterJoined 0 a m t=weakCellValue c.u c.index a m t := he 0 t ht
  have eP : quarterJoined 1 a m t=weakCellValue c.p c.index a m t := he 1 t ht
  have eZ : quarterJoined 2 a m t=weakCellValue c.z c.index a m t := he 2 t ht
  have eW : quarterJoined 3 a m t=weakCellValue c.w c.index a m t := he 3 t ht
  have hu : 0<weakCellValue c.u c.index a m t := by
    rw [← eU]
    exact quarterBudget.speedLower_pos.trans_le (quarter_bounds ha hm hT).1
  have h := weakCell_equations c a m t hp hu
  have hD (o : Fin 4) : quarterDefect a m o t=weakCellDefect c o a m t := quarter_defect_eq hj ht o
  dsimp only at h ⊢
  rw [← eU,← eP,← eZ,← eW,← hD 0,← hD 1,← hD 2,← hD 3] at h
  have hnear (o : Fin 4) : quarterJoined o a m =ᶠ[𝓝 t] weakCellValue (weakField c o) c.index a m :=
    eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) (fun s hs => he o s hs)
  exact ⟨h.1.congr_of_eventuallyEq (hnear 0),h.2.1.congr_of_eventuallyEq (hnear 1),
    h.2.2.1.congr_of_eventuallyEq (hnear 2),h.2.2.2.congr_of_eventuallyEq (hnear 3)⟩

def weakQuarterCandidate {a m : ℝ} (ha : a∈Icc (2:ℝ) aUpper) (hm : |m|≤1/4) :
    WeakApproximation quarterBudget a m where
  grid := weakPartition
  U := quarterJoined 0 a m
  P := quarterJoined 1 a m
  Z := quarterJoined 2 a m
  W := quarterJoined 3 a m
  D := quarterDefect a m
  uCont := quarter_continuous 0 a m
  pCont := quarter_continuous 1 a m
  zCont := quarter_continuous 2 a m
  wCont := quarter_continuous 3 a m
  uBound _ ht := (quarter_bounds ha hm ht).1
  pBound _ ht := (quarter_bounds ha hm ht).2.1
  zBound _ ht := (quarter_bounds ha hm ht).2.2.1
  wBound _ ht := (quarter_bounds ha hm ht).2.2.2
  defects _ hj _ ht := ⟨quarter_defect_bound hj ha hm ht 0,quarter_defect_bound hj ha hm ht 1,
    quarter_defect_bound hj ha hm ht 2,quarter_defect_bound hj ha hm ht 3⟩
  derivatives _ hj _ ht := quarter_derivatives hj ha hm ht

private theorem quarter_endpoint {a m : ℝ} (ha : a∈Icc (2:ℝ) aUpper) (hm : |m|≤1/4) :
    -(137/1000:ℝ)≤quarterJoined 3 a m 1+quarterJoined 3 a (-m) 1 ∧
      quarterJoined 3 a m 1+quarterJoined 3 a (-m) 1≤-(73/1000:ℝ) := by
  have ht : (1:ℝ)∈Icc (weakNode 7) (weakNode 8) :=
    ⟨(weakPartition.bounded 7 (by decide)).2,weakNode_end.ge⟩
  obtain ⟨_,hy,hz⟩ := weak_coordinates ha hm ht
  unfold quarterJoined
  rw [weakJoin_endpoint _ (fun j hj => quarter_seam hj 3 a m),
    weakJoin_endpoint _ (fun j hj => quarter_seam hj 3 a (-m))]
  have h₁ : weakX 7 1=1 := by norm_num [weakX]
  have hz' : weakZCoord (-m)=-weakZCoord m := by unfold weakZCoord; ring
  let value := fun x z => realCandidate (weakCellAt 7).w x (weakY a) z
  change -(137/1000:ℝ)≤value (weakX 7 1) (weakZCoord m)+value (weakX 7 1) (weakZCoord (-m)) ∧
    value (weakX 7 1) (weakZCoord m)+value (weakX 7 1) (weakZCoord (-m))≤-(73/1000:ℝ)
  rw [h₁,hz']
  exact endpointQuarter_sound (weakCellAt_shape (by decide : 7<8)) weakCellAt_endpoint hy hz

theorem weak_quarter_certificate (N : SmoothNormalizedFamily) : N.QuarterThirdBound := by
  intro a ha m hm
  have hμ : |m|≤1/4 := by rw [abs_of_pos hm.1]; exact hm.2.le
  have hneg : |-m|≤1/4 := by simpa only [abs_neg] using hμ
  have hA : Real.sqrt 3<a := by
    apply lt_of_lt_of_le _ ha.1
    exact (sq_lt_sq₀ (Real.sqrt_nonneg 3) (by norm_num : (0:ℝ)≤2)).mp
      (by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]; norm_num)
  obtain ⟨hl,hu⟩ := quarter_endpoint ha hμ
  have h := weak_endpoint_from_approximations N hA (weakQuarterCandidate ha hμ)
    (weakQuarterCandidate ha hneg) hl hu
  constructor <;> norm_num [quarterBudget] at h ⊢ <;> linarith [h.1,h.2]

theorem physicalAmplitude_strictUnimodality_from_flanks (hf : FlanksAccepted) :
    ∃ A : ℝ → ℝ, (∀ m > 0, IsVdpAmplitude m (A m)) ∧
      ∃ peak ∈ Ioo (16/5 : ℝ) (17/5), deriv A peak=0 ∧
        StrictMonoOn A (Ioc 0 peak) ∧ StrictAntiOn A (Ici peak) ∧
        IsPositivePeak A peak ∧ (∀ ν, IsPositivePeak A ν → ν=peak) :=
  physicalAmplitude_strictUnimodality_from_quarter hf (weak_quarter_certificate canonicalFamily)

#print axioms weak_quarter_certificate
#print axioms physicalAmplitude_strictUnimodality_from_flanks

end

end VdPUnimodality
