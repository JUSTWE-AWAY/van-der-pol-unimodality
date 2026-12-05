module

public import FastCompactCore

@[expose] public section

namespace OdaniUnimodal.Replay

def packBase : ℤ := 2^512

structure PackedPoly where
  value : ℤ
  mass : ℕ
  size : ℕ

namespace PackedPoly

def input (p : Poly) : PackedPoly :=
  ⟨p.foldr (fun a b => a+packBase*b) 0,(p.map Int.natAbs).sum,p.length⟩

def add (p q : PackedPoly) : PackedPoly :=
  ⟨p.value+q.value,p.mass+q.mass,max p.size q.size⟩

def scale (c : ℤ) (p : PackedPoly) : PackedPoly :=
  ⟨c*p.value,c.natAbs*p.mass,p.size⟩

def mul (p q : PackedPoly) : PackedPoly :=
  ⟨p.value*q.value,p.mass*q.mass,p.size+q.size-1⟩

end PackedPoly

def compactLow (z : ℤ) : ℤ :=
  let r := z % packBase
  if packBase/2≤r then r-packBase else r

def compactNegativeSum : ℕ→ℤ→ℤ
  | 0, _ => 0
  | n+1, z =>
    let l := compactLow z
    min 0 l + compactNegativeSum n ((z-l)/packBase)

def packedClip (want : ℤ) (p : PackedPoly) : Bool :=
  let z := want*p.value
  let a := compactLow z
  decide (want.natAbs*p.mass < packBase.toNat/4 ∧
    0≤a+compactNegativeSum (p.size-1) ((z-a)/packBase))

def packedUNumerators (sp : Space) (h beta sigma : ℤ) (p : Poly) : PackedPoly × PackedPoly :=
  let v := PackedPoly.input p
  let common := X*T^5*M
  let d1 := (PackedPoly.input sp.z).mul (v.mul (PackedPoly.input (derivative p)))
  let d2 := (v.mul v).scale h
  let d3 := (PackedPoly.input sp.c).scale (-2*h*X*T^3*M*Q^2)
  let b := PackedPoly.input (bpoly sp beta)
  let slope := (b.mul ((PackedPoly.input sp.z).mul v)).scale (-sigma*2*h*Q)
  ((d1.add d2).scale common |>.add d3, slope)

def packedRNumerator (sp : Space) (h beta sigma : ℤ) (p v : Poly) : PackedPoly :=
  let w := PackedPoly.input p
  let u := PackedPoly.input v
  let v2 := u.mul u
  let b := PackedPoly.input (bpoly sp beta)
  let d := PackedPoly.input (weightedDerivative sp h 2 p)
  let term1 := (v2.mul d).scale (X*T^4)
  let term2 := (v2.mul b).scale (-sigma*2*h*Q)
  let term3 := ((PackedPoly.input sp.c).mul w).scale (2*h*X*T^2*Q^2)
  (term1.add term2).add term3

def packedU (sp : Space) (h beta sigma want ml mh : ℤ) (v : Poly) : Bool :=
  let (a,b) := packedUNumerators sp h beta sigma v
  (positive v && decide (a.size≤17 ∧ b.size≤17) &&
    packedClip want (a.add (b.scale ml)) &&
    (if ml=mh then true else packedClip want (a.add (b.scale mh)))) ||
    fastU sp h beta sigma want ml mh v

def packedR (sp : Space) (h beta sigma want : ℤ) (w ul uh : Poly) : Bool :=
  let a := packedRNumerator sp h beta sigma w ul
  let b := packedRNumerator sp h beta sigma w uh
  (decide (a.size≤25 ∧ b.size≤25) && packedClip want a && packedClip want b) ||
    fastR sp h beta sigma want w (mul ul ul) (mul uh uh)

def packedPiece (m : Cell) (sigma t h : Int) (polys : List Poly) : Bool :=
  let sp := space t h
  let ul := curve polys 0
  let uh := curve polys 1
  let rl := curve polys 4
  let rh := curve polys 5
  let mc := midpoint m
  let betaL := if sigma=1 then m.betaLo else m.betaHi
  let betaH := if sigma=1 then m.betaHi else m.betaLo
  decide (polys.length=curveCount m ∧ (sigma=1 ∨ sigma= -1)) &&
  polys.all (fun p=>decide (p.length=9)) &&
  packedU sp h betaL sigma (-1) m.lo m.hi ul &&
  packedU sp h betaH sigma 1 m.lo m.hi uh &&
  packedU sp h m.betaLo sigma sigma mc mc (curve polys 2) &&
  packedU sp h m.betaHi sigma (-sigma) mc mc (curve polys 3) &&
  packedR sp h (adverse m sigma (-1)) sigma (-1) rl ul uh &&
  packedR sp h (adverse m sigma 1) sigma 1 rh ul uh &&
  (if m.mode=1 then sCheck sp h (-sigma) (curve polys 6) ul uh rl rh else true)

def packedStep (m : Cell) (sigma : Int) (state : ShootState) (seg : Segment) : Option ShootState :=
  let (t,c0) := state
  let h := seg.width
  if ¬ (0≤t ∧ 0<h ∧ t+h≤T ∧ c0.length=curveCount m ∧ seg.tails.length=curveCount m) then none else
    let polys := List.zipWith (fun c p => c::p) c0 seg.tails
    if packedPiece m sigma t h polys then some (t+h,polys.map List.sum) else none

def packedRun (m : Cell) (sigma : Int) : List Segment → ShootState → Option ShootState
  | [], state => some state
  | first::rest, state => do
      let next ← packedStep m sigma state first
      packedRun m sigma rest next

end OdaniUnimodal.Replay
