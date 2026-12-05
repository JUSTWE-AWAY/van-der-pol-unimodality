module

public import UnimodalInteger

@[expose] public section

namespace OdaniUnimodal.Replay

def clipped (want : Int) (p : Poly) : Bool :=
  decide (0 ≤ want*p.headD 0 + (p.tail.map (fun a => min 0 (want*a))).sum)

/-- Constant plus all adverse monomials is a lower bound on every
Bernstein control. Use the original Bernstein check when it is too loose. -/
def fastSigned (want : Int) (rows : List Poly) (p : Poly) : Bool :=
  (decide (p.length≤rows.length) && clipped want p) || signed want rows p

def fastU (sp : Space) (h beta sigma want ml mh : Int) (v : Poly) : Bool :=
  let (a,b) := uNumerators sp h beta sigma v
  positive v && decide (a.length≤17 ∧ b.length≤17) &&
    fastSigned want weights16 (add a (scale ml b)) &&
    (if ml=mh then true else fastSigned want weights16 (add a (scale mh b)))

def fastR (sp : Space) (h beta sigma want : Int) (w ul2 uh2 : Poly) : Bool :=
  fastSigned want weights24 (rNumerator sp h beta sigma w ul2) &&
    fastSigned want weights24 (rNumerator sp h beta sigma w uh2)

def fastPiece (m : Cell) (sigma t h : Int) (polys : List Poly) : Bool :=
  let sp := space t h
  let ul := curve polys 0
  let uh := curve polys 1
  let ul2 := mul ul ul
  let uh2 := mul uh uh
  let rl := curve polys 4
  let rh := curve polys 5
  let mc := midpoint m
  let betaL := if sigma=1 then m.betaLo else m.betaHi
  let betaH := if sigma=1 then m.betaHi else m.betaLo
  decide (polys.length=curveCount m ∧ (sigma=1 ∨ sigma= -1)) &&
  polys.all (fun p=>decide (p.length=9)) &&
  fastU sp h betaL sigma (-1) m.lo m.hi ul &&
  fastU sp h betaH sigma 1 m.lo m.hi uh &&
  fastU sp h m.betaLo sigma sigma mc mc (curve polys 2) &&
  fastU sp h m.betaHi sigma (-sigma) mc mc (curve polys 3) &&
  fastR sp h (adverse m sigma (-1)) sigma (-1) rl ul2 uh2 &&
  fastR sp h (adverse m sigma 1) sigma 1 rh ul2 uh2 &&
  (if m.mode=1 then sCheck sp h (-sigma) (curve polys 6) ul uh rl rh else true)

def fastStep (m : Cell) (sigma : Int) (state : ShootState) (seg : Segment) : Option ShootState :=
  let (t,c0) := state
  let h := seg.width
  if ¬ (0≤t ∧ 0<h ∧ t+h≤T ∧ c0.length=curveCount m ∧ seg.tails.length=curveCount m) then none else
    let polys := List.zipWith (fun c p => c::p) c0 seg.tails
    if fastPiece m sigma t h polys then some (t+h,polys.map List.sum) else none

def fastRun (m : Cell) (sigma : Int) : List Segment → ShootState → Option ShootState
  | [], state => some state
  | first::rest, state => do
      let next ← fastStep m sigma state first
      fastRun m sigma rest next

end OdaniUnimodal.Replay
