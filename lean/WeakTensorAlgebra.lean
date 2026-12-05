import WeakPackedTerms
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option Elab.async false

namespace UnimodalityKernel

open UnimodalityWeak

def hornerValue {R : Type*} [Semiring R] (q : List R) (x : R) : R :=
  q.foldr (fun c a => c+x*a) 0

def vecValue {R : Type*} [Ring R] (p : Vec) (z : R) : R :=
  hornerValue (p.map fun c : ℤ => (c:R)) z

def matValue {R : Type*} [Ring R] (p : Mat) (y z : R) : R :=
  hornerValue (p.map fun v => vecValue v z) y

def tensorValue {R : Type*} [Ring R] (p : Tensor) (x y z : R) : R :=
  hornerValue (p.map fun m => matValue m y z) x

theorem tensorValue_int (p : Tensor) (x y z : ℤ) :
    tensorValue p x y z = evalTensor p x y z := by
  simp [tensorValue,matValue,vecValue,hornerValue,evalTensor,evalMat,evalVec]

def vecTerms (i j : ℕ) (p : Vec) : Terms :=
  p.zipIdx.map fun a => ⟨a.1,i,j,a.2⟩

def matTerms (i : ℕ) (p : Mat) : Terms :=
  p.zipIdx.flatMap fun a => vecTerms i a.2 a.1

def tensorTerms (p : Tensor) : Terms :=
  p.zipIdx.flatMap fun a => matTerms a.2 a.1

private theorem map_flat_sum {A B R : Type*} [AddMonoid R]
    (l : List A) (f : A→List B) (g : B→R) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem sum_zip_horner {A R : Type*} [CommRing R]
    (l : List A) (f : A→R) (x : R) (j : ℕ) :
    ((l.zipIdx j).map (fun a => f a.1*x^a.2)).sum =
      x^j*hornerValue (l.map f) x := by
  induction l generalizing j with
  | nil => simp [hornerValue]
  | cons a l ih =>
    rw [List.zipIdx_cons,List.map_cons,List.sum_cons,ih]
    simp only [List.map_cons,hornerValue,List.foldr_cons,pow_succ]
    ring

private theorem vecTerms_eval {R : Type*} [CommRing R] (p : Vec) (i j : ℕ) (x y z : R) :
    termsValue (vecTerms i j p) x y z = x^i*y^j*vecValue p z := by
  simp only [termsValue,vecTerms,List.map_map,Function.comp_def,termValue]
  simp_rw [show ∀ v : ℤ × ℕ, (v.1:R)*x^i*y^j*z^v.2 =
    (x^i*y^j)*((v.1:R)*z^v.2) by intro v; ring]
  rw [List.sum_map_mul_left,sum_zip_horner p (fun c : ℤ => (c:R)) z 0]
  simp [vecValue]

private theorem matTerms_eval {R : Type*} [CommRing R] (p : Mat) (i : ℕ) (x y z : R) :
    termsValue (matTerms i p) x y z = x^i*matValue p y z := by
  simp only [termsValue,matTerms,map_flat_sum]
  change ((p.zipIdx).map (fun a => termsValue (vecTerms i a.2 a.1) x y z)).sum=_
  simp_rw [vecTerms_eval,show ∀ v : Vec × ℕ, x^i*y^v.2*vecValue v.1 z =
    x^i*(vecValue v.1 z*y^v.2) by intro v; ring]
  rw [List.sum_map_mul_left,sum_zip_horner p (fun v => vecValue v z) y 0]
  simp [matValue]

theorem tensorTerms_eval {R : Type*} [CommRing R] (p : Tensor) (x y z : R) :
    termsValue (tensorTerms p) x y z=tensorValue p x y z := by
  simp only [termsValue,tensorTerms,map_flat_sum]
  change ((p.zipIdx).map (fun a => termsValue (matTerms a.2 a.1) x y z)).sum=_
  simp_rw [matTerms_eval,show ∀ v : Mat × ℕ, x^v.2*matValue v.1 y z =
    matValue v.1 y z*x^v.2 by intro v; ring]
  rw [sum_zip_horner p (fun m => matValue m y z) x 0]
  simp [tensorValue]

private theorem sum_zip_ignore {A : Type*} (l : List A) (f : A→ℕ) (j : ℕ) :
    ((l.zipIdx j).map (fun a => f a.1)).sum = (l.map f).sum := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem fold_add_sum {A : Type*} (l : List A) (f : A→ℕ) (n : ℕ) :
    l.foldl (fun s a => s+f a) n=n+(l.map f).sum := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => simp [ih,Nat.add_assoc]

private theorem vecTerms_mass (i j : ℕ) (p : Vec) : termsMass (vecTerms i j p)=normVec p := by
  simp [termsMass,vecTerms,List.map_map,Function.comp_def,sum_zip_ignore,normVec,fold_add_sum]

private theorem matTerms_mass (i : ℕ) (p : Mat) : termsMass (matTerms i p)=normMat p := by
  simp only [termsMass,matTerms,map_flat_sum]
  change ((p.zipIdx).map fun v => termsMass (vecTerms i v.2 v.1)).sum=_
  simp [vecTerms_mass,sum_zip_ignore,normMat,fold_add_sum]

theorem tensorTerms_mass (p : Tensor) : termsMass (tensorTerms p)=normTensor p := by
  simp only [termsMass,tensorTerms,map_flat_sum]
  change ((p.zipIdx).map fun v => termsMass (matTerms v.2 v.1)).sum=_
  simp [matTerms_mass,sum_zip_ignore,normTensor,fold_add_sum]

private theorem zip_idx_mem {A : Type*} (l : List A) {n k : ℕ} {v : A}
    (h : (v,k)∈l.zipIdx n) : v∈l ∧ k<n+l.length := by
  induction l generalizing n with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with he|ht
    · cases he
      exact ⟨List.mem_cons_self,by simp⟩
    · have h' := ih ht
      exact ⟨List.mem_cons_of_mem _ h'.1,by simp only [List.length_cons]; omega⟩

def TensorBox (p : Tensor) (i j k : ℕ) : Prop :=
  p.length ≤ i+1 ∧ ∀ m ∈ p, m.length ≤ j+1 ∧ ∀ v ∈ m, v.length ≤ k+1

theorem tensorTerms_degree {p : Tensor} {i j k : ℕ} (hp : TensorBox p i j k) :
    InDegree (tensorTerms p) i j k := by
  intro t ht
  obtain ⟨⟨m,mi⟩,hm,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨v,mj⟩,hv,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨a,mk⟩,ha,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hm',hmi⟩ := zip_idx_mem p hm
  obtain ⟨hv',hmj⟩ := zip_idx_mem m hv
  obtain ⟨_,hmk⟩ := zip_idx_mem v ha
  have hlen := hp.1
  have h := hp.2 m hm'
  have h' := h.2 v hv'
  exact ⟨by dsimp at hmi ⊢; omega,by dsimp at hmj ⊢; omega,by dsimp at hmk ⊢; omega⟩

theorem tensorBox_of_shape {p : Tensor} (h : shapePass p = true) : TensorBox p 8 3 12 := by
  unfold shapePass at h
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  refine ⟨h.1.le,fun m hm => ?_⟩
  refine ⟨(h.2 m hm).1.le,fun v hv => ((h.2 m hm).2 v hv).le⟩

private theorem zipWith_scale_bounds (p : Tensor) (weights : List Int) {j k : ℕ}
    (h : ∀ m ∈ p, m.length ≤ j+1 ∧ ∀ v ∈ m, v.length ≤ k+1) :
    ∀ m ∈ List.zipWith scaleMat weights p,
      m.length ≤ j+1 ∧ ∀ v ∈ m, v.length ≤ k+1 := by
  induction weights generalizing p with
  | nil => simp
  | cons w ws ih =>
    cases p with
    | nil => simp
    | cons m ms =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · obtain ⟨hlen,hr⟩ := h m List.mem_cons_self
        refine ⟨by simpa [scaleMat] using hlen,?_⟩
        intro v hv
        obtain ⟨r,hrm,rfl⟩ := List.mem_map.mp hv
        simpa [scaleVec] using hr r hrm
      · exact ih ms (fun m hm => h m (List.mem_cons_of_mem _ hm)) a ha

theorem derivativeBox {p : Tensor} {i j k : ℕ} (h : TensorBox p (i+1) j k) :
    TensorBox (timeDerivative p) i j k := by
  unfold timeDerivative
  let ws := (List.range p.length).map Int.ofNat
  have he : List.zipWith (fun k v => scaleMat (Int.ofNat k) v) (List.range p.length) p =
      List.zipWith scaleMat ws p := by
    simp [ws,List.zipWith_map_left]
  rw [he]
  refine ⟨?_,fun m hm => zipWith_scale_bounds p ws h.2 m (List.mem_of_mem_drop hm)⟩
  have hh : (List.zipWith scaleMat ws p).length ≤ p.length := by simp [List.length_zipWith]
  rw [List.length_drop]
  have h' := h.1
  omega

#print axioms tensorTerms_eval
#print axioms tensorTerms_degree
#print axioms derivativeBox

end UnimodalityKernel
