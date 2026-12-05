import WeakTensorAlgebra
import Mathlib.Tactic.FinCases

set_option Elab.async false
set_option maxHeartbeats 900000

namespace UnimodalityKernel

open UnimodalityWeak

structure BoundedTerms where
  terms : Terms
  i : ℕ
  j : ℕ
  k : ℕ
  mass : ℕ
  degree : InDegree terms i j k
  mass_le : termsMass terms ≤ mass

namespace BoundedTerms

def singleton (t : IntTerm) : BoundedTerms :=
  ⟨[t],t.i,t.j,t.k,t.coeff.natAbs,fun _ h => by
    rcases List.mem_singleton.mp h with rfl
    exact ⟨le_rfl,le_rfl,le_rfl⟩,by simp [termsMass]⟩

def const (a : ℤ) : BoundedTerms := singleton ⟨a,0,0,0⟩
def x : BoundedTerms := singleton ⟨1,1,0,0⟩
def y : BoundedTerms := singleton ⟨1,0,1,0⟩
def z : BoundedTerms := singleton ⟨1,0,0,1⟩

def ofTensor (p : Tensor) {i j k : ℕ} (h : TensorBox p i j k) : BoundedTerms :=
  ⟨tensorTerms p,i,j,k,normTensor p,tensorTerms_degree h,(tensorTerms_mass p).le⟩

def add (p q : BoundedTerms) : BoundedTerms :=
  ⟨p.terms++q.terms,max p.i q.i,max p.j q.j,max p.k q.k,p.mass+q.mass,
    (p.degree.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)).append
      (q.degree.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)),
    by simpa only [termsMass_append] using add_le_add p.mass_le q.mass_le⟩

def neg (p : BoundedTerms) : BoundedTerms :=
  ⟨p.terms.map termNeg,p.i,p.j,p.k,p.mass,p.degree.map_neg,by simpa only [termsMass_neg] using p.mass_le⟩

def mul (p q : BoundedTerms) : BoundedTerms :=
  ⟨termsMul p.terms q.terms,p.i+q.i,p.j+q.j,p.k+q.k,p.mass*q.mass,p.degree.mul q.degree,
    by simpa only [termsMass_mul] using Nat.mul_le_mul p.mass_le q.mass_le⟩

def pow (p : BoundedTerms) (d : ℕ) : BoundedTerms :=
  ⟨termsPow p.terms d,p.i*d,p.j*d,p.k*d,p.mass^d,p.degree.pow d,
    by rw [termsMass_pow]; exact Nat.pow_le_pow_left p.mass_le d⟩

instance : Add BoundedTerms := ⟨add⟩
instance : Sub BoundedTerms := ⟨fun p q => add p (neg q)⟩
instance : Mul BoundedTerms := ⟨mul⟩
instance : Pow BoundedTerms ℕ := ⟨pow⟩

abbrev value {R : Type*} [CommRing R] (a b c : R) (p : BoundedTerms) : R :=
  termsValue p.terms a b c

@[simp] theorem value_const {R : Type*} [CommRing R] (a b c : R) (d : ℤ) :
    value a b c (const d) = (d:R) := by simp [const,singleton,termsValue,termValue]

@[simp] theorem value_x {R : Type*} [CommRing R] (a b c : R) : value a b c x = a := by
  simp [x,singleton,termsValue,termValue]

@[simp] theorem value_y {R : Type*} [CommRing R] (a b c : R) : value a b c y = b := by
  simp [y,singleton,termsValue,termValue]

@[simp] theorem value_z {R : Type*} [CommRing R] (a b c : R) : value a b c z = c := by
  simp [z,singleton,termsValue,termValue]

@[simp] theorem value_add {R : Type*} [CommRing R] (a b c : R) (p q : BoundedTerms) :
    value a b c (p+q)=value a b c p+value a b c q :=
  termsValue_append _ _ _ _ _

@[simp] theorem value_sub {R : Type*} [CommRing R] (a b c : R) (p q : BoundedTerms) :
    value a b c (p-q)=value a b c p-value a b c q := by
  change termsValue (p.terms++q.terms.map termNeg) a b c=_
  rw [termsValue_append,termsValue_neg,sub_eq_add_neg]

@[simp] theorem value_mul {R : Type*} [CommRing R] (a b c : R) (p q : BoundedTerms) :
    value a b c (p*q)=value a b c p*value a b c q :=
  termsValue_mul _ _ _ _ _

@[simp] theorem value_pow {R : Type*} [CommRing R] (a b c : R) (p : BoundedTerms) (d : ℕ) :
    value a b c (p^d)=value a b c p^d :=
  termsValue_pow _ _ _ _ _

@[simp] theorem value_tensor {R : Type*} [CommRing R] (a b c : R) (p : Tensor) {i j k : ℕ}
    (h : TensorBox p i j k) : value a b c (ofTensor p h)=tensorValue p a b c :=
  tensorTerms_eval _ _ _ _

@[simp] theorem mass_add (p q : BoundedTerms) : (p+q).mass=p.mass+q.mass := rfl
@[simp] theorem mass_sub (p q : BoundedTerms) : (p-q).mass=p.mass+q.mass := rfl
@[simp] theorem mass_mul (p q : BoundedTerms) : (p*q).mass=p.mass*q.mass := rfl
@[simp] theorem mass_pow (p : BoundedTerms) (n : ℕ) : (p^n).mass=p.mass^n := rfl
@[simp] theorem mass_const (x : ℤ) : (const x).mass=x.natAbs := rfl
@[simp] theorem mass_x : x.mass=1 := rfl
@[simp] theorem mass_y : y.mass=1 := rfl
@[simp] theorem mass_z : z.mass=1 := rfl
@[simp] theorem mass_tensor (p : Tensor) {i j k : ℕ} (h : TensorBox p i j k) :
    (ofTensor p h).mass=normTensor p := rfl

end BoundedTerms

/-- The denominator-cleared residual formula over a coefficient
representation. It is interpreted both in a polynomial algebra and in
the numeric ring used by the original checker. -/
def clearedResidual {A : Type*} [Add A] [Sub A] [Mul A] [Pow A ℕ]
    (atom : ℤ→A) (order idx : ℕ) (X Y Z U P V W Ux Px Vx Wx : A) : A :=
  let tn := atom (Int.ofNat (2*idx+1))+X
  let sn := atom (Int.ofNat sDen)-tn^2
  let bn := (atom 32378209+atom 378209*Y)*sn^2-atom (Int.ofNat bDen)
  let D := atom (Int.ofNat dataScale)
  let S := atom (Int.ofNat sDen)
  let Bd := atom (Int.ofNat bDen)
  let T := atom (Int.ofNat timeDen)
  match order with
  | 0 => S*Bd*T*atom 2*(tn*U*Ux+U^2)-atom (Int.ofNat (2*residualDen 0/sDen))*sn-
      atom 2*D*S*Z*bn*tn*U
  | 1 => S*Bd*T*(tn*U^2*Px+U^2*P)+atom 2*D^2*Bd*T*sn*P-atom 2*D*S*bn*tn*U^2
  | 2 => S*(tn*U^3*Vx+U^3*V)+atom 2*D^2*sn*U*V-atom 4*D^2*sn*P^2
  | _ => S*(tn*U^4*Wx+U^4*W)+atom 2*D^2*sn*U^2*W-atom 12*D^2*sn*U*P*V+
      atom 12*D^2*sn*P^3

def realResidualNumerator (order : ℕ) (c : CellData) (x y z : ℝ) : ℝ :=
  let v := fun p => tensorValue p x y z
  clearedResidual (fun i => (i:ℝ)) order c.index x y z
    (v c.u) (v c.p) (v c.z) (v c.w)
    (v (timeDerivative c.u)) (v (timeDerivative c.p)) (v (timeDerivative c.z)) (v (timeDerivative c.w))

theorem cellBoxes {c : CellData} (h : cellShape c=true) :
    TensorBox c.u 8 3 12 ∧ TensorBox c.p 8 3 12 ∧ TensorBox c.z 8 3 12 ∧ TensorBox c.w 8 3 12 := by
  simp only [cellShape,Bool.and_eq_true] at h
  exact ⟨tensorBox_of_shape h.1.1.1.2,tensorBox_of_shape h.1.1.2,tensorBox_of_shape h.1.2,
    tensorBox_of_shape h.2⟩

def residualBox (o : ℕ) (c : CellData) (h : cellShape c=true) : BoundedTerms :=
  let hb := cellBoxes h
  clearedResidual BoundedTerms.const o c.index BoundedTerms.x BoundedTerms.y BoundedTerms.z
    (.ofTensor c.u hb.1) (.ofTensor c.p hb.2.1) (.ofTensor c.z hb.2.2.1) (.ofTensor c.w hb.2.2.2)
    (.ofTensor (timeDerivative c.u) (derivativeBox hb.1))
    (.ofTensor (timeDerivative c.p) (derivativeBox hb.2.1))
    (.ofTensor (timeDerivative c.z) (derivativeBox hb.2.2.1))
    (.ofTensor (timeDerivative c.w) (derivativeBox hb.2.2.2))

theorem residualBox_packed (o : Fin 4) (c : CellData) (h : cellShape c=true) :
    let B := base (layout o.val)
    (residualBox o.val c h).value B (B^(layout o.val).timeStride) (B^((layout o.val).timeStride*(layout o.val).bStride))
      = packedResidual o.val c := by
  fin_cases o <;>
    simp [residualBox,clearedResidual,packedResidual,tensorValue_int]

theorem residualBox_real (o : Fin 4) (c : CellData) (h : cellShape c=true) (x y z : ℝ) :
    (residualBox o.val c h).value x y z=realResidualNumerator o.val c x y z := by
  fin_cases o <;> simp [residualBox,clearedResidual,realResidualNumerator]

theorem residualBox_mass (o : Fin 4) (c : CellData) (h : cellShape c=true) :
    (residualBox o.val c h).mass=coarseResidualNorm o.val c := by
  have ht : (2*(c.index:ℤ)+1).natAbs=2*c.index+1 := by
    rw [show (2*(c.index:ℤ)+1) = ((2*c.index+1:ℕ):ℤ) by push_cast; rfl]
    rfl
  have hd : (2*(residualDen 0:ℤ)/(sDen:ℤ)).natAbs=2*residualDen 0/sDen := by
    decide +kernel
  fin_cases o <;> simp [residualBox,clearedResidual,coarseResidualNorm,Nat.add_assoc,ht,hd]

private theorem exponent_box (o : Fin 4) (c : CellData) (h : cellShape c=true) :
    let r := layout o.val
    let P := residualBox o.val c h
    P.i<r.timeStride ∧ P.j<r.bStride ∧ P.i+r.timeStride*(P.j+r.bStride*P.k)<2^r.level := by
  fin_cases o
  · change 16<17 ∧ 6<7 ∧ 16+17*(6+7*24)<2^12
    decide +kernel
  · change 24<25 ∧ 9<10 ∧ 24+25*(9+10*36)<2^14
    decide +kernel
  · change 32<33 ∧ 12<13 ∧ 32+33*(12+13*48)<2^15
    decide +kernel
  · change 40<41 ∧ 15<16 ∧ 40+41*(15+16*60)<2^16
    decide +kernel

theorem residualBox_layout (o : Fin 4) (c : CellData) (h : cellShape c=true) :
    let r := layout o.val
    ∀ t∈(residualBox o.val c h).terms,
      t.i<r.timeStride ∧ t.j<r.bStride ∧ digitIndex r t<2^r.level := by
  dsimp only
  intro t ht
  let P := residualBox o.val c h
  let r := layout o.val
  have hc := P.degree t ht
  have hb := exponent_box o c h
  have hd : digitIndex r t≤P.i+r.timeStride*(P.j+r.bStride*P.k) :=
    Nat.add_le_add hc.1 (Nat.mul_le_mul_left _ (Nat.add_le_add hc.2.1 (Nat.mul_le_mul_left _ hc.2.2)))
  exact ⟨hc.1.trans_lt hb.1,hc.2.1.trans_lt hb.2.1,hd.trans_lt hb.2.2⟩

theorem weakResidual_integer_bound (o : Fin 4) (c : CellData)
    (hp : residualPass o.val c=true) {x y z : ℝ}
    (hx : |x|≤1) (hy : |y|≤1) (hz : |z|≤1) :
    |realResidualNumerator o.val c x y z| * ((residualCap o.val).2:ℝ) ≤
      ((residualCap o.val).1:ℝ)*(residualDen o.val:ℝ) := by
  simp only [residualPass,Bool.and_eq_true,decide_eq_true_eq] at hp
  let r := layout o.val
  let P := residualBox o.val c hp.1
  have hdeg := residualBox_layout o c hp.1
  let digits := coefficientDigits r P.terms
  have hb : 2≤base r := by fin_cases o <;> decide +kernel
  have hB : (Int.ofNat (base r).toNat) = base r := Int.toNat_of_nonneg (by omega)
  have hmass := P.mass_le.trans (residualBox_mass o c hp.1).le
  have hcoef : ∀ d∈digits, 2*|d|≤base r-2 := by
    intro d hd
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
    have h := (digit_abs_le_mass r P.terms i).trans (Int.ofNat_le.mpr hmass)
    have hlt := hp.2.1
    change coarseResidualNorm o.val c < (base r).toNat/4 at hlt
    omega
  have hread : balancedTreeL1 (splitPowers (base r) r.level) (packedResidual o.val c) =
      (digits.map Int.natAbs).sum := by
    have hpack : termsValue P.terms (base r) ((base r)^r.timeStride)
        ((base r)^(r.timeStride*r.bStride)) = packedResidual o.val c :=
      residualBox_packed o c hp.1
    rw [← hpack,← encodeDigits_terms r P.terms (fun t ht => (hdeg t ht).2.2)]
    exact balancedTreeL1_correct hb r.level digits List.length_ofFn hcoef
  have hnum := hp.2.2
  rw [hread] at hnum
  have hreal := terms_bound_by_digits hdeg hx hy hz
  rw [← residualBox_real o c hp.1 x y z]
  exact (mul_le_mul_of_nonneg_right hreal (Nat.cast_nonneg _)).trans (by exact_mod_cast hnum)

#print axioms residualBox_packed
#print axioms weakResidual_integer_bound

end UnimodalityKernel
