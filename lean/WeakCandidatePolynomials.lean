import WeakQuarterRanges
import WeakTensorCalculus
import WeakQuarter

set_option Elab.async false
set_option maxHeartbeats 1200000

namespace VdPUnimodality

open Set UnimodalityWeak UnimodalityKernel OdaniUnimodal.Replay

noncomputable section

def weakNode (j : ℕ) : ℝ := (j:ℝ)/8

def weakX (j : ℕ) (t : ℝ) : ℝ := 16*t-(2*(j:ℝ)+1)
def weakY (a : ℝ) : ℝ := (8000000*a^2-32378209)/378209
def weakZCoord (m : ℝ) : ℝ := 2*m

theorem weak_coordinates {j : ℕ} {a m t : ℝ}
    (ha : a∈Icc (2:ℝ) aUpper) (hm : |m|≤1/4)
    (ht : t∈Icc (weakNode j) (weakNode (j+1))) :
    |weakX j t|≤1 ∧ |weakY a|≤1 ∧ |weakZCoord m|≤1/2 := by
  have ht₀ := ht.1
  have ht₁ := ht.2
  unfold weakNode at ht₀ ht₁
  push_cast at ht₁
  have ha₀ : (4:ℝ)≤a^2 := by
    simpa only [show (2:ℝ)^2=4 by norm_num] using
      pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) ha.1 2
  have ha₁ : a^2≤aUpper^2 := pow_le_pow_left₀ (zero_le_two.trans ha.1) ha.2 2
  have ha₁' : a^2≤16378209/4000000 := by
    norm_num [aUpper] at ha₁ ⊢
    exact ha₁
  have hm₁ := abs_le.mp hm
  simp only [weakX,weakY,weakZCoord,abs_le]
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith [hm₁.1,hm₁.2]

def weakCellValue (p : Tensor) (j : ℕ) (a m t : ℝ) : ℝ :=
  realCandidate p (weakX j t) (weakY a) (weakZCoord m)

def weakCellSlope (p : Tensor) (j : ℕ) (a m t : ℝ) : ℝ :=
  16*weakCellValue (timeDerivative p) j a m t

theorem weakCellValue_derivative (p : Tensor) (j : ℕ) (a m t : ℝ) :
    HasDerivAt (weakCellValue p j a m) (weakCellSlope p j a m t) t := by
  have hx : HasDerivAt (weakX j) 16 t := by
    have hd : HasDerivAt (fun s : ℝ => 16*s) 16 t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (16:ℝ)
    exact hd.sub_const (2*(j:ℝ)+1)
  have h := ((hasDerivAt_tensorValue p (weakX j t) (weakY a) (weakZCoord m)).scomp t hx).div_const
    (dataScale:ℝ)
  convert h using 1
  · rfl
  · simp [weakCellSlope,weakCellValue,realCandidate,smul_eq_mul,mul_div_assoc]

def weakCellDefect (c : CellData) (o : Fin 4) (a m t : ℝ) : ℝ :=
  realResidualNumerator o.val c (weakX c.index t) (weakY a) (weakZCoord m)/(residualDen o.val:ℝ)

def weakDefectCap (o : Fin 4) : ℝ := ![d0Max,d1Max,d2Max,d3Max] o

theorem weakCellDefect_bound (c : CellData) (o : Fin 4) (hp : residualPass o.val c=true)
    {a m t : ℝ} (ha : a∈Icc (2:ℝ) aUpper) (hm : |m|≤1/4)
    (ht : t∈Icc (weakNode c.index) (weakNode (c.index+1))) :
    |weakCellDefect c o a m t|≤weakDefectCap o := by
  obtain ⟨hx,hy,hz⟩ := weak_coordinates ha hm ht
  have h := weakResidual_integer_bound o c hp hx hy (hz.trans (by norm_num))
  have hden : 0<(residualDen o.val:ℝ) := by
    fin_cases o <;> norm_num [residualDen,sDen,bDen,dataScale,timeDen]
  have hcap : 0<((residualCap o.val).2:ℝ) := by
    fin_cases o <;> norm_num [residualCap]
  have hc : ((residualCap o.val).1:ℝ)/((residualCap o.val).2:ℝ)=weakDefectCap o := by
    fin_cases o <;> norm_num [residualCap,weakDefectCap,d0Max,d1Max,d2Max,d3Max]
  rw [weakCellDefect,abs_div,abs_of_pos hden,← hc]
  exact (div_le_div_iff₀ hden hcap).mpr h

theorem weakCellDefect_formula (c : CellData) (a m t : ℝ) :
    let val := fun p => weakCellValue p c.index a m t
    let der := fun p => weakCellSlope p c.index a m t
    let u := val c.u
    let p := val c.p
    let z := val c.z
    let w := val c.w
    let f := firstForcing (a^2) 1 t
    let s := 1-t^2
    weakCellDefect c 0 a m t=t*u*der c.u+u^2-2*s-m*f*t*u ∧
    weakCellDefect c 1 a m t=t*u^2*der c.p+(u^2+2*s)*p-f*t*u^2 ∧
    weakCellDefect c 2 a m t=t*u^3*der c.z+(u^3+2*s*u)*z-4*s*p^2 ∧
    weakCellDefect c 3 a m t=t*u^4*der c.w+(u^4+2*s*u^2)*w-12*s*u*p*z+12*s*p^3 := by
  have hx : 2*(c.index:ℝ)+1+weakX c.index t=16*t := by unfold weakX; ring
  have hy : 32378209+378209*weakY a=8000000*a^2 := by unfold weakY; ring
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    simp [weakCellDefect,realResidualNumerator,clearedResidual,Int.ofNat_eq_natCast]
    rw [hx]
    try rw [hy]
    simp only [weakCellSlope,weakCellValue,realCandidate,firstForcing,weakZCoord,one_mul]
    norm_num [residualDen,sDen,bDen,dataScale,timeDen]
    ring

theorem weakCell_equations (c : CellData) (a m t : ℝ) (ht : 0<t)
    (hu : 0<weakCellValue c.u c.index a m t) :
    let f := firstForcing (a^2) 1 t
    let u := weakCellValue c.u c.index a m t
    let p := weakCellValue c.p c.index a m t
    let z := weakCellValue c.z c.index a m t
    let w := weakCellValue c.w c.index a m t
    let d := fun o => weakCellDefect c o a m t
    HasDerivAt (weakCellValue c.u c.index a m) (shootDrift t u+m*f+d 0/(t*u)) t ∧
    HasDerivAt (weakCellValue c.p c.index a m) (linShoot t u*p+f+d 1/(t*u^2)) t ∧
    HasDerivAt (weakCellValue c.z c.index a m) (linShoot t u*z+4*(1-t^2)*p^2/(t*u^3)+d 2/(t*u^3)) t ∧
    HasDerivAt (weakCellValue c.w c.index a m) (linShoot t u*w+12*(1-t^2)*p*z/(t*u^3)-
      12*(1-t^2)*p^3/(t*u^4)+d 3/(t*u^4)) t := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := weakCellDefect_formula c a m t
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [h₀]
    convert weakCellValue_derivative c.u c.index a m t using 1
    unfold shootDrift
    field_simp [ht.ne',hu.ne']
    ring
  · rw [h₁]
    convert weakCellValue_derivative c.p c.index a m t using 1
    unfold linShoot
    field_simp [ht.ne',hu.ne']
    ring
  · rw [h₂]
    convert weakCellValue_derivative c.z c.index a m t using 1
    unfold linShoot
    field_simp [ht.ne',hu.ne']
    ring
  · rw [h₃]
    convert weakCellValue_derivative c.w c.index a m t using 1
    unfold linShoot
    field_simp [ht.ne',hu.ne']
    ring

#print axioms weakCellDefect_bound
#print axioms weakCell_equations

end

end VdPUnimodality
