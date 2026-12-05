import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! Integer replay for the finite m=1/2 candidate. The polynomial coefficient
array is a rectangular tensor. Products are recomputed by signed Kronecker
evaluation, with explicit coarse coefficient and exponent layout bounds. -/

namespace UnimodalityKernel

abbrev Vec := List Int
abbrev Mat := List Vec
abbrev Tensor := List Mat

structure CellData where
  index : Nat
  u : Tensor
  p : Tensor
  z : Tensor
  w : Tensor

def dataScale : Nat := 2 ^ 50
def timeDen : Nat := 16
def sDen : Nat := timeDen ^ 2
def bDen : Nat := 8000000 * timeDen ^ 4

def scaleVec (k : Int) (v : Vec) : Vec := v.map (k * ·)
def scaleMat (k : Int) (m : Mat) : Mat := m.map (scaleVec k)
def addVec (v q : Vec) : Vec := List.zipWith (· + ·) v q
def addMat (v q : Mat) : Mat := List.zipWith addVec v q
def sumVecs (xs : List Vec) : Vec := match xs with
  | [] => []
  | x :: rest => rest.foldl addVec x
def sumMats (xs : List Mat) : Mat := match xs with
  | [] => []
  | x :: rest => rest.foldl addMat x
def weightedVec (weights : Vec) (v : Mat) : Vec := sumVecs (List.zipWith scaleVec weights v)
def weightedMat (weights : Vec) (v : Tensor) : Mat := sumMats (List.zipWith scaleMat weights v)
def dot (v q : Vec) : Int := (List.zipWith (· * ·) v q).sum

def applyTime (weights : Mat) (p : Tensor) : Tensor := weights.map fun w => weightedMat w p
def applyB (weights : Mat) (p : Tensor) : Tensor := p.map fun u => weights.map fun w => weightedVec w u
def applyMu (weights : Mat) (p : Tensor) : Tensor := p.map fun u => u.map fun v => weights.map fun w => dot w v

def normVec (p : Vec) : Nat := p.foldl (fun s v => s + v.natAbs) 0
def normMat (p : Mat) : Nat := p.foldl (fun s v => s + normVec v) 0
def normTensor (p : Tensor) : Nat := p.foldl (fun s v => s + normMat v) 0

def evalVec (p : Vec) (z : Int) : Int := p.foldr (fun c acc => c + z * acc) 0
def evalMat (p : Mat) (y z : Int) : Int := evalVec (p.map fun v => evalVec v z) y
def evalTensor (p : Tensor) (x y z : Int) : Int := evalVec (p.map fun v => evalMat v y z) x

def timeDerivative (p : Tensor) : Tensor :=
  (List.zipWith (fun k v => scaleMat (Int.ofNat k) v) (List.range p.length) p).drop 1
def atTime (p : Tensor) (s : Int) : Mat :=
  weightedMat ((List.range p.length).map fun k => s ^ k) p

def shapePass (p : Tensor) : Bool :=
  p.length == 9 && p.all (fun v => v.length == 4 && v.all fun r => r.length == 13)
def cellShape (c : CellData) : Bool :=
  c.index < 8 && shapePass c.u && shapePass c.p && shapePass c.z && shapePass c.w

def seamPass (l r : CellData) : Bool :=
  decide (l.index + 1 = r.index ∧
    atTime l.u 1 = atTime r.u (-1) ∧ atTime l.p 1 = atTime r.p (-1) ∧
    atTime l.z 1 = atTime r.z (-1) ∧ atTime l.w 1 = atTime r.w (-1))

def chooseDen (n : Nat) : Nat :=
  (List.range (n + 1)).foldl (fun d j => Nat.lcm d (n.choose j)) 1

/-- Integer matrix for power on [-1,1] to degree n Bernstein on [0,1].
The common denominator is chooseDen n, built from exact binomial coefficients. -/
def signedWeights (n : Nat) : Mat :=
  let L := chooseDen n
  (List.range (n + 1)).map fun i =>
    (List.range (n + 1)).map fun k =>
      ((List.range (min i k + 1)).map fun j =>
        (-1 : Int) ^ (k - j) * (2 : Int) ^ j *
          Int.ofNat (k.choose j * i.choose j * (L / n.choose j))).sum

def unitWeights (n : Nat) : Mat :=
  let L := chooseDen n
  (List.range (n + 1)).map fun i =>
    (List.range (n + 1)).map fun k => Int.ofNat (i.choose k * (L / n.choose k))

def candidateBernstein (p : Tensor) : Tensor :=
  applyMu (signedWeights 12) (applyB (signedWeights 3) (applyTime (signedWeights 8) p))

def allTensor (f : Int → Bool) (p : Tensor) : Bool := p.all fun a => a.all fun b => b.all f

def candidatePass (c : CellData) : Bool :=
  let D := dataScale * chooseDen 8 * chooseDen 3 * chooseDen 12
  let pu := candidateBernstein c.u
  let pp := candidateBernstein c.p
  let pz := candidateBernstein c.z
  let pw := candidateBernstein c.w
  cellShape c &&
    allTensor (fun x => decide (Int.ofNat (61218761687267 * D) ≤ 62500000000000 * x)) pu &&
    allTensor (fun x => decide (x.natAbs * 1000000000000000 ≤ 779792246614647 * D)) pp &&
    allTensor (fun x => decide (x.natAbs * 1000000000000000 ≤ 298948683608129 * D)) pz &&
    allTensor (fun x => decide (x.natAbs * 500000000000000 ≤ 69913476565359 * D)) pw

def endpointPass (c : CellData) : Bool :=
  let q := atTime c.w 1
  let even := q.map fun v => (List.range 7).map fun i => 2 * (v[2 * i]?).getD 0
  let B := applyMu (unitWeights 6) (applyB (signedWeights 3) [even])
  let D := dataScale * chooseDen 3 * chooseDen 6
  c.index == 7 && allTensor (fun x => decide (
    -(Int.ofNat (31418958417029 * D)) ≤ 281474976710656 * x ∧
    281474976710656 * x ≤ -(Int.ofNat (13267514827087 * D)))) B

structure Layout where
  timeStride : Nat
  bStride : Nat
  bits : Nat
  level : Nat

/-- The first two strides exceed the maximum time and b exponents of the
indicated cleared residual, so integer exponent addition cannot alias them.
The padded digit count is 2^level. -/
def layout (order : Nat) : Layout :=
  match order with
  | 0 => ⟨17, 7, 176, 12⟩
  | 1 => ⟨25, 10, 224, 14⟩
  | 2 => ⟨33, 13, 240, 15⟩
  | _ => ⟨41, 16, 288, 16⟩

def base (r : Layout) : Int := 2 ^ r.bits

def residualDen (order : Nat) : Nat :=
  match order with
  | 0 => dataScale ^ 2 * sDen * bDen * timeDen * 2
  | 1 => dataScale ^ 3 * sDen * bDen * timeDen
  | 2 => dataScale ^ 4 * sDen
  | _ => dataScale ^ 5 * sDen

/-- Exact integer evaluation of the cleared residual from the four
candidate coefficient tensors; time is (2*index+1+x)/16, b is
(32378209+378209*y)/8000000, mu is z/2. -/
def packedResidual (order : Nat) (c : CellData) : Int :=
  let r := layout order
  let X := base r
  let Y := X ^ r.timeStride
  let Z := X ^ (r.timeStride * r.bStride)
  let tn := Int.ofNat (2 * c.index + 1) + X
  let sn := Int.ofNat sDen - tn ^ 2
  let bn := (32378209 + 378209 * Y) * sn ^ 2 - Int.ofNat bDen
  let U := evalTensor c.u X Y Z
  let P := evalTensor c.p X Y Z
  let V := evalTensor c.z X Y Z
  let W := evalTensor c.w X Y Z
  let Ux := evalTensor (timeDerivative c.u) X Y Z
  let Px := evalTensor (timeDerivative c.p) X Y Z
  let Vx := evalTensor (timeDerivative c.z) X Y Z
  let Wx := evalTensor (timeDerivative c.w) X Y Z
  let D : Int := Int.ofNat dataScale
  let S : Int := Int.ofNat sDen
  let Bd : Int := Int.ofNat bDen
  let T : Int := Int.ofNat timeDen
  match order with
  | 0 => S * Bd * T * 2 * (tn * U * Ux + U ^ 2) -
      Int.ofNat (2 * residualDen 0 / sDen) * sn - 2 * D * S * Z * bn * tn * U
  | 1 => S * Bd * T * (tn * U ^ 2 * Px + U ^ 2 * P) +
      2 * D ^ 2 * Bd * T * sn * P - 2 * D * S * bn * tn * U ^ 2
  | 2 => S * (tn * U ^ 3 * Vx + U ^ 3 * V) +
      2 * D ^ 2 * sn * U * V - 4 * D ^ 2 * sn * P ^ 2
  | _ => S * (tn * U ^ 4 * Wx + U ^ 4 * W) +
      2 * D ^ 2 * sn * U ^ 2 * W - 12 * D ^ 2 * sn * U * P * V + 12 * D ^ 2 * sn * P ^ 3

/-- A crude integer coefficient-norm bound on the cleared residual; its
only use is to ensure signed digits cannot carry into their neighbors. -/
def coarseResidualNorm (order : Nat) (c : CellData) : Nat :=
  let tn := 2 * c.index + 2
  let sn := sDen + tn ^ 2
  let bn := (32378209 + 378209) * sn ^ 2 + bDen
  let U := normTensor c.u
  let P := normTensor c.p
  let V := normTensor c.z
  let W := normTensor c.w
  let Ux := normTensor (timeDerivative c.u)
  let Px := normTensor (timeDerivative c.p)
  let Vx := normTensor (timeDerivative c.z)
  let Wx := normTensor (timeDerivative c.w)
  let D := dataScale
  match order with
  | 0 => sDen * bDen * timeDen * 2 * (tn * U * Ux + U ^ 2) +
      (2 * residualDen 0 / sDen) * sn + 2 * D * sDen * bn * tn * U
  | 1 => sDen * bDen * timeDen * (tn * U ^ 2 * Px + U ^ 2 * P) +
      2 * D ^ 2 * bDen * timeDen * sn * P + 2 * D * sDen * bn * tn * U ^ 2
  | 2 => sDen * (tn * U ^ 3 * Vx + U ^ 3 * V) +
      2 * D ^ 2 * sn * U * V + 4 * D ^ 2 * sn * P ^ 2
  | _ => sDen * (tn * U ^ 4 * Wx + U ^ 4 * W) +
      2 * D ^ 2 * sn * U ^ 2 * W + 12 * D ^ 2 * sn * U * P * V + 12 * D ^ 2 * sn * P ^ 3

def splitPowers (B : Int) (level : Nat) : List Int :=
  ((List.range level).reverse).map fun i => B ^ ((2 : Nat) ^ i)

/-- Divide-and-conquer balanced digit absolute sum. A base-B block is split
at B^(2^j) with a centered residue; the coefficient bound B/4 makes each
actual block lie strictly within the centered interval. -/
def balancedTreeL1 : List Int → Int → Nat
  | [], z => z.natAbs
  | d :: tail, z =>
    let r := z % d
    let l := if d / 2 ≤ r then r - d else r
    balancedTreeL1 tail l + balancedTreeL1 tail ((z - l) / d)

def residualCap (order : Nat) : Nat × Nat :=
  match order with
  | 0 => (4849961891, 1000000000000000)
  | 1 => (2312324431, 100000000000000)
  | 2 => (894610229, 15625000000000)
  | _ => (19372158089, 62500000000000)

def residualPass (order : Nat) (c : CellData) : Bool :=
  let r := layout order
  let B := base r
  let cap := residualCap order
  let L := balancedTreeL1 (splitPowers B r.level) (packedResidual order c)
  cellShape c && decide (coarseResidualNorm order c < B.toNat / 4 ∧
    L * cap.2 ≤ cap.1 * residualDen order)

end UnimodalityKernel
