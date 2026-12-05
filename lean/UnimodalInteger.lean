module

public import UnimodalWeights

/-! Independent exact integer replay of the triangular polynomial data.
All numeric obligations in `checkPiece` are computable with integer lists.
The weight matrices have separate kernel equalities to a binomial spec. -/

@[expose] public section

namespace OdaniUnimodal.Replay

abbrev Poly := List Int

def T : Int := 2^30
def M : Int := 5*2^22
def X : Int := 2^30
def Q : Int := 2^48

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::add p q

def scale (c : Int) (p : Poly) : Poly := p.map (c*·)

def mul : Poly → Poly → Poly
  | [], _ => []
  | [a], q => scale a q
  | a::b::p, q => add (scale a q) (0::mul (b::p) q)

def derivativeAux : Nat → Poly → Poly
  | _, [] => []
  | k, a::p => (Int.ofNat k*a)::derivativeAux (k+1) p

def derivative (p : Poly) : Poly := derivativeAux 1 p.tail

def dot : Poly → Poly → Int
  | a::p, b::q => a*b+dot p q
  | _, _ => 0

def applyWeights (rows : List Poly) (p : Poly) : Poly := rows.map fun w => dot w p

def signed (want : Int) (rows : List Poly) (p : Poly) : Bool :=
  decide (p.length ≤ rows.length) && (applyWeights rows p).all (fun c => decide (0≤want*c))

def positive (p : Poly) : Bool :=
  decide (0 < p.headD 0 + (p.tail.map (min 0)).sum) ||
    (applyWeights weights8 p).all (fun c => decide (0<c))

def coeff (p : Poly) (i : Nat) : Int := (p[i]?).getD 0

structure Space where
  z : Poly
  c : Poly
  c2 : Poly

def space (t h : Int) : Space :=
  let z := [t,h]
  let c := add [T*T] (scale (-1) (mul z z))
  ⟨z,c,mul c c⟩

def bpoly (sp : Space) (beta : Int) : Poly :=
  add (scale beta sp.c2) [-(X*T^4)]

/-- Residual split into constant and mu-tick coefficient, using direct
VV' (the primary Python verifier differentiates V² instead). -/
def uNumerators (sp : Space) (h beta sigma : Int) (v : Poly) : Poly × Poly :=
  let common := X*T^5*M
  let d1 := mul sp.z (mul v (derivative v))
  let d2 := scale h (mul v v)
  let d3 := scale (-2*h*X*T^3*M*Q^2) sp.c
  let b := bpoly sp beta
  let slope := scale (-sigma*2*h*Q) (mul b (mul sp.z v))
  (add (scale common (add d1 d2)) d3, slope)

def uCheck (sp : Space) (h beta sigma want ml mh : Int) (v : Poly) : Bool :=
  let (base,slope) := uNumerators sp h beta sigma v
  let a := applyWeights weights16 base
  let b := applyWeights weights16 slope
  positive v && decide (base.length≤17 ∧ slope.length≤17) &&
    (List.zipWith (fun c d => decide (0≤want*(c+ml*d) ∧ 0≤want*(c+mh*d))) a b).all id

def weightedDerivative (sp : Space) (h weight : Int) (w : Poly) : Poly :=
  add (mul sp.z (derivative w)) (scale (weight*h) w)

def rNumerator (sp : Space) (h beta sigma : Int) (w v2 : Poly) : Poly :=
  let b := bpoly sp beta
  let term1 := scale (X*T^4) (mul v2 (weightedDerivative sp h 2 w))
  let term2 := scale (-sigma*2*h*Q) (mul v2 b)
  let term3 := scale (2*h*X*T^2*Q^2) (mul sp.c w)
  add (add term1 term2) term3

def rCheck (sp : Space) (h beta sigma want : Int) (w ul uh : Poly) : Bool :=
  signed want weights24 (rNumerator sp h beta sigma w (mul ul ul)) &&
    signed want weights24 (rNumerator sp h beta sigma w (mul uh uh))

def sCheck (sp : Space) (h want : Int) (w ul uh rl rh : Poly) : Bool :=
  let ul2 := mul ul ul
  let uh2 := mul uh uh
  let ups := [mul ul2 ul, mul ul2 uh, mul uh2 ul, mul uh2 uh]
  let rs := [mul rl rl, mul rl rh, mul rh rh]
  let d := weightedDerivative sp h 3 w
  let cw := mul sp.c w
  let forces := rs.map fun p => applyWeights weights32 (scale (12*h*Q^2) (mul sp.c p))
  (List.range 4).all fun k =>
    let j := Int.ofNat k
    let v := (ups[k]?).getD []
    let lin := add (scale (3-j) ul) (scale j uh)
    let base := add (scale (3*T^2) (mul v d)) (scale (2*h*Q^2) (mul cw lin))
    let nums := applyWeights weights32 base
    decide (base.length≤33) && forces.all (fun f =>
      (List.zipWith (fun a b => decide (0≤want*(a-b))) nums f).all id)

structure Cell where
  lo : Int
  hi : Int
  betaLo : Int
  betaHi : Int
  /-- 0=INC, 1=TRANS, 2=DEC. -/
  mode : Nat
  deriving Repr, DecidableEq

structure Segment where
  width : Int
  tails : List Poly
  deriving Repr, DecidableEq

def midpoint (m : Cell) : Int := (m.lo+m.hi)/2
def curveCount (m : Cell) : Nat := if m.mode=1 then 7 else 6

def adverse (m : Cell) (sigma want : Int) : Int :=
  if 0<sigma*want then m.betaHi else m.betaLo

def validMeta (m : Cell) : Bool :=
  decide (0<m.lo ∧ m.lo<m.hi ∧ 3*X<m.betaLo ∧ m.betaLo<m.betaHi ∧ m.mode≤2)

def initialU (want c : Int) : Bool := decide (0<c ∧ 0≤want*(c*c-2*Q^2))

def initialR (m : Cell) (sigma want c : Int) : Bool :=
  let beta := adverse m sigma want
  decide (0≤want*(3*X*c-sigma*2*Q*(beta-X)))

def initialS (m : Cell) (sigma c : Int) : Bool :=
  let want := -sigma
  let beta := if 0<want then m.betaHi else m.betaLo
  let left := 8*c*c*(3*X)^4
  let right := Q^2*(2*(beta-X))^4
  if 0<want then decide (0≤c ∧ right≤left)
  else decide (c≤0 ∨ left≤right)

def initialCheck (m : Cell) (sigma : Int) (vals : List Int) : Bool :=
  decide (vals.length=curveCount m ∧ (sigma=1 ∨ sigma= -1)) &&
  initialU (-1) (coeff vals 0) && initialU 1 (coeff vals 1) &&
  initialU sigma (coeff vals 2) && initialU (-sigma) (coeff vals 3) &&
  initialR m sigma (-1) (coeff vals 4) && initialR m sigma 1 (coeff vals 5) &&
  (if m.mode=1 then initialS m sigma (coeff vals 6) else true)

def curve (polys : List Poly) (i : Nat) : Poly := (polys[i]?).getD []

def checkPiece (m : Cell) (sigma t h : Int) (polys : List Poly) : Bool :=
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
  uCheck sp h betaL sigma (-1) m.lo m.hi ul &&
  uCheck sp h betaH sigma 1 m.lo m.hi uh &&
  uCheck sp h m.betaLo sigma sigma mc mc (curve polys 2) &&
  uCheck sp h m.betaHi sigma (-sigma) mc mc (curve polys 3) &&
  rCheck sp h (adverse m sigma (-1)) sigma (-1) rl ul uh &&
  rCheck sp h (adverse m sigma 1) sigma 1 rh ul uh &&
  (if m.mode=1 then sCheck sp h (-sigma) (curve polys 6) ul uh rl rh else true)

abbrev ShootState := Int × List Int

def checkStep (m : Cell) (sigma : Int) (state : ShootState) (seg : Segment) : Option ShootState :=
  let (t,c0) := state
  let h := seg.width
  if ¬ (0≤t ∧ 0<h ∧ t+h≤T ∧ c0.length=curveCount m ∧ seg.tails.length=curveCount m) then none else
    let polys := List.zipWith (fun c p => c::p) c0 seg.tails
    if checkPiece m sigma t h polys then some (t+h,polys.map List.sum) else none

def runChunk (m : Cell) (sigma : Int) : List Segment → ShootState → Option ShootState
  | [], state => some state
  | first::rest, state => do
      let next ← checkStep m sigma state first
      runChunk m sigma rest next

theorem runChunk_append (m : Cell) (sigma : Int) (a b : List Segment) (state : ShootState) :
    runChunk m sigma (a++b) state = (runChunk m sigma a state).bind (runChunk m sigma b) := by
  induction a generalizing state with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.cons_append,runChunk]
    cases h : checkStep m sigma state first with
    | none => rfl
    | some n => exact ih n

def endpointPass (m : Cell) (minus plus : List Int) : Bool :=
  let hlo := coeff plus 4-coeff minus 5
  let hhi := coeff plus 5-coeff minus 4
  let dh := Int.ofNat (max hlo.natAbs hhi.natAbs)
  let mc := midpoint m
  let dist := max (mc-m.lo) (m.hi-mc)
  let rootLo := -(coeff plus 2-coeff minus 2)*M-dh*dist
  let rootHi := (coeff plus 3-coeff minus 3)*M-dh*dist
  let deriv := if m.mode=0 then -hhi else if m.mode=2 then hlo else coeff plus 6-coeff minus 6
  decide (minus.length=curveCount m ∧ plus.length=curveCount m ∧ hlo≤hhi ∧ 0<rootLo ∧ 0<rootHi ∧ 0<deriv)

def checkCell (m : Cell) (mi : List Int) (ms : List Segment) (pi : List Int) (ps : List Segment) : Bool :=
  if validMeta m && initialCheck m (-1) mi && initialCheck m 1 pi then
    match runChunk m (-1) ms (0,mi), runChunk m 1 ps (0,pi) with
    | some (tm,me), some (tp,pe) => decide (tm=T ∧ tp=T) && endpointPass m me pe
    | _,_ => false
  else false

theorem checkCell_of_parts {m : Cell} {mi pi me pe : List Int} {ms ps : List Segment}
    (hv : validMeta m=true) (hmi : initialCheck m (-1) mi=true) (hpi : initialCheck m 1 pi=true)
    (hm : runChunk m (-1) ms (0,mi)=some (T,me))
    (hp : runChunk m 1 ps (0,pi)=some (T,pe)) (he : endpointPass m me pe=true) :
    checkCell m mi ms pi ps=true := by
  simp [checkCell,hv,hmi,hpi,hm,hp,he]

def modePass (m : Cell) (a b : Int) : Bool :=
  if m.hi≤a then decide (m.mode=0)
  else if b≤m.lo then decide (m.mode=2)
  else decide (a≤m.lo ∧ m.hi≤b ∧ m.mode=1)

def coverWalk (transLo transHi upper : Int) : List Cell → Int → Bool
  | [], here => decide (here=upper)
  | c::rest, here => validMeta c && decide (here=c.lo) && modePass c transLo transHi &&
      coverWalk transLo transHi upper rest c.hi

def coverPass (lower upper transLo transHi : Int) (cells : List Cell) : Bool :=
  decide (lower<upper ∧ transLo<transHi ∧ cells.length>0) &&
  coverWalk transLo transHi upper cells lower

end OdaniUnimodal.Replay

#print axioms OdaniUnimodal.Replay.runChunk_append
#print axioms OdaniUnimodal.Replay.checkCell_of_parts
