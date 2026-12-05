import PackedDigitsProof
import SensitivityArithmetic

set_option Elab.async false

namespace UnimodalityKernel

open UnimodalityWeak Finset
open scoped BigOperators

abbrev Terms := List IntTerm

def termMul (p q : IntTerm) : IntTerm :=
  ⟨p.coeff*q.coeff,p.i+q.i,p.j+q.j,p.k+q.k⟩

def termNeg (p : IntTerm) : IntTerm := {p with coeff := -p.coeff}

def termsMul (p q : Terms) : Terms := p.flatMap fun t => q.map (termMul t)

def termsPow (p : Terms) : ℕ→Terms
  | 0 => [⟨1,0,0,0⟩]
  | n+1 => termsMul p (termsPow p n)

def termValue {R : Type*} [CommRing R] (x y z : R) (t : IntTerm) : R :=
  (t.coeff:R)*x^t.i*y^t.j*z^t.k

def termsValue {R : Type*} [CommRing R] (p : Terms) (x y z : R) : R :=
  (p.map (termValue x y z)).sum

def termsMass (p : Terms) : ℕ := (p.map fun t => t.coeff.natAbs).sum

def InDegree (p : Terms) (i j k : ℕ) : Prop :=
  ∀ t ∈ p, t.i ≤ i ∧ t.j ≤ j ∧ t.k ≤ k

theorem InDegree.mono {p : Terms} {i j k i' j' k' : ℕ} (h : InDegree p i j k)
    (hi : i ≤ i') (hj : j ≤ j') (hk : k ≤ k') : InDegree p i' j' k' :=
  fun t ht => ⟨(h t ht).1.trans hi,(h t ht).2.1.trans hj,(h t ht).2.2.trans hk⟩

theorem InDegree.append {p q : Terms} {i j k : ℕ}
    (hp : InDegree p i j k) (hq : InDegree q i j k) : InDegree (p++q) i j k :=
  fun t ht => (List.mem_append.mp ht).elim (hp t) (hq t)

theorem InDegree.map_neg {p : Terms} {i j k : ℕ} (h : InDegree p i j k) :
    InDegree (p.map termNeg) i j k := by
  intro t ht
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
  exact h w hw

theorem InDegree.mul {p q : Terms} {i j k i' j' k' : ℕ}
    (hp : InDegree p i j k) (hq : InDegree q i' j' k') :
    InDegree (termsMul p q) (i+i') (j+j') (k+k') := by
  intro t ht
  obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
  exact ⟨add_le_add (hp a ha).1 (hq b hb).1,
    add_le_add (hp a ha).2.1 (hq b hb).2.1,add_le_add (hp a ha).2.2 (hq b hb).2.2⟩

theorem InDegree.pow {p : Terms} {i j k : ℕ} (h : InDegree p i j k) (n : ℕ) :
    InDegree (termsPow p n) (i*n) (j*n) (k*n) := by
  induction n with
  | zero =>
    intro t ht
    rcases List.mem_singleton.mp ht with rfl
    exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | succ n ih =>
    simpa only [termsPow,Nat.mul_succ,add_comm] using h.mul ih

@[simp] theorem termsValue_append {R : Type*} [CommRing R] (p q : Terms) (x y z : R) :
    termsValue (p++q) x y z = termsValue p x y z+termsValue q x y z := by
  simp [termsValue]

@[simp] theorem termsMass_append (p q : Terms) : termsMass (p++q) = termsMass p+termsMass q := by
  simp [termsMass]

@[simp] theorem termsValue_neg {R : Type*} [CommRing R] (p : Terms) (x y z : R) :
    termsValue (p.map termNeg) x y z = -termsValue p x y z := by
  induction p with
  | nil => simp [termsValue]
  | cons t p ih =>
    simp only [termsValue,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp [termValue,termNeg,add_comm]

@[simp] theorem termsMass_neg (p : Terms) : termsMass (p.map termNeg) = termsMass p := by
  simp [termsMass,List.map_map,Function.comp_def,termNeg]

private theorem termValue_mul {R : Type*} [CommRing R] (p q : IntTerm) (x y z : R) :
    termValue x y z (termMul p q) = termValue x y z p * termValue x y z q := by
  simp only [termValue,termMul,Int.cast_mul,pow_add]
  ring

@[simp] theorem termsValue_mul {R : Type*} [CommRing R] (p q : Terms) (x y z : R) :
    termsValue (termsMul p q) x y z = termsValue p x y z*termsValue q x y z := by
  induction p with
  | nil => simp [termsMul,termsValue]
  | cons t p ih =>
    change termsValue (q.map (termMul t) ++ termsMul p q) x y z = _
    rw [termsValue_append,ih]
    simp [termsValue,List.map_map,Function.comp_def,termValue_mul,List.sum_map_mul_left,add_mul]

@[simp] theorem termsMass_mul (p q : Terms) : termsMass (termsMul p q) = termsMass p*termsMass q := by
  induction p with
  | nil => simp [termsMul,termsMass]
  | cons t p ih =>
    change termsMass (q.map (termMul t) ++ termsMul p q) = _
    rw [termsMass_append,ih]
    simp [termsMass,List.map_map,Function.comp_def,termMul,Int.natAbs_mul,List.sum_map_mul_left,add_mul]

@[simp] theorem termsValue_pow {R : Type*} [CommRing R] (p : Terms) (x y z : R) (n : ℕ) :
    termsValue (termsPow p n) x y z = (termsValue p x y z)^n := by
  induction n with
  | zero => simp [termsPow,termsValue,termValue]
  | succ n ih => simp [termsPow,ih,pow_succ']

@[simp] theorem termsMass_pow (p : Terms) (n : ℕ) : termsMass (termsPow p n) = (termsMass p)^n := by
  induction n with
  | zero => simp [termsPow,termsMass]
  | succ n ih => simp [termsPow,ih,pow_succ']

def digitIndex (r : Layout) (t : IntTerm) : ℕ :=
  t.i+r.timeStride*(t.j+r.bStride*t.k)

def digitCoeff (r : Layout) (p : Terms) (d : ℕ) : ℤ :=
  (p.map fun t => if digitIndex r t=d then t.coeff else 0).sum

def coefficientDigits (r : Layout) (p : Terms) : List ℤ :=
  List.ofFn fun d : Fin (2^r.level) => digitCoeff r p d

theorem digit_abs_le_mass (r : Layout) (p : Terms) (d : ℕ) :
    |digitCoeff r p d| ≤ (termsMass p:ℤ) := by
  induction p with
  | nil => simp [digitCoeff,termsMass]
  | cons t p ih =>
    simp only [digitCoeff,termsMass,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    exact (abs_add_le _ _).trans (add_le_add
      (by split <;> simp) ih)

private theorem digit_group_sum {R : Type*} [CommRing R] {r : Layout} {n : ℕ}
    (p : Terms) (h : ∀ t∈p, digitIndex r t<n) (v : ℕ→R) :
    (∑ d∈range n, (digitCoeff r p d:R)*v d) =
      (p.map (fun t => (t.coeff:R)*v (digitIndex r t))).sum := by
  induction p with
  | nil => simp [digitCoeff]
  | cons t p ih =>
    have ht := h t (List.mem_cons_self)
    have hp := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [digitCoeff,List.map_cons,List.sum_cons,Int.cast_add,add_mul,Finset.sum_add_distrib] at hp ⊢
    rw [hp]
    congr 1
    rw [Finset.sum_eq_single_of_mem (digitIndex r t) (mem_range.mpr ht)]
    · simp
    · intro d hd hne
      simp [Ne.symm hne]

private theorem encodeDigits_ofFn (B : ℤ) {n : ℕ} (f : Fin n → ℤ) :
    encodeDigits B (List.ofFn f) = ∑ d : Fin n, f d * B^d.val := by
  induction n with
  | zero => simp [encodeDigits]
  | succ n ih =>
    rw [List.ofFn_succ,encodeDigits,Fin.sum_univ_succ,ih,Finset.mul_sum]
    simp [pow_succ,mul_comm,mul_left_comm]

theorem encodeDigits_terms (r : Layout) (p : Terms) (h : ∀ t∈p, digitIndex r t<2^r.level) :
    encodeDigits (base r) (coefficientDigits r p) =
      termsValue p (base r) ((base r)^r.timeStride) ((base r)^(r.timeStride*r.bStride)) := by
  rw [coefficientDigits,encodeDigits_ofFn,
    Fin.sum_univ_eq_sum_range (fun d => digitCoeff r p d * base r^d)]
  have hs := digit_group_sum p h (fun d => base r^d)
  simp only [Int.cast_id] at hs
  rw [hs]
  unfold termsValue
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [termValue,Int.cast_id,digitIndex,pow_add,pow_mul]
  ring

private theorem recoveredIndex {r : Layout} {t : IntTerm} (hi : t.i<r.timeStride)
    (hj : t.j<r.bStride) :
    digitIndex r t % r.timeStride=t.i ∧
      digitIndex r t / r.timeStride % r.bStride=t.j ∧
      digitIndex r t / r.timeStride / r.bStride=t.k := by
  have hdiv : digitIndex r t / r.timeStride=t.j+r.bStride*t.k := by
    rw [digitIndex,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hi,zero_add]
  rw [hdiv]
  refine ⟨?_,?_,?_⟩
  · rw [digitIndex,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
  · rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hj,zero_add]

theorem terms_bound_by_digits {r : Layout} {p : Terms} {x y z : ℝ}
    (h : ∀ t∈p, t.i<r.timeStride ∧ t.j<r.bStride ∧ digitIndex r t<2^r.level)
    (hx : |x|≤1) (hy : |y|≤1) (hz : |z|≤1) :
    |termsValue p x y z|≤(((coefficientDigits r p).map Int.natAbs).sum:ℝ) := by
  let value (d : ℕ) := x^(d%r.timeStride)*y^(d/r.timeStride%r.bStride)*z^(d/r.timeStride/r.bStride)
  have hv (d : ℕ) : |value d|≤1 := by
    simp only [value,abs_mul,abs_pow]
    have h₁ : |x|^(d%r.timeStride)≤1 := pow_le_one₀ (abs_nonneg _) hx
    have h₂ : |y|^(d/r.timeStride%r.bStride)≤1 := pow_le_one₀ (abs_nonneg _) hy
    have h₃ : |z|^(d/r.timeStride/r.bStride)≤1 := pow_le_one₀ (abs_nonneg _) hz
    calc
      _ ≤ (1:ℝ)*1*1 := by gcongr
      _ = 1 := by norm_num
  have heq : (∑ d ∈ range (2^r.level), (digitCoeff r p d:ℝ)*value d)=termsValue p x y z := by
    rw [digit_group_sum p (fun t ht => (h t ht).2.2) value]
    unfold termsValue
    congr 1
    apply List.map_congr_left
    intro t ht
    obtain ⟨h₁,h₂,h₃⟩ := recoveredIndex (h t ht).1 (h t ht).2.1
    simp [termValue,value,h₁,h₂,h₃,mul_assoc]
  rw [← heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [coefficientDigits,List.map_ofFn,List.sum_ofFn,Nat.cast_sum,Function.comp_apply]
  rw [Fin.sum_univ_eq_sum_range (fun d => ((digitCoeff r p d).natAbs:ℝ))]
  apply Finset.sum_le_sum
  intro n hn
  rw [abs_mul,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact mul_le_of_le_one_right (by positivity) (hv n)

#print axioms encodeDigits_terms
#print axioms terms_bound_by_digits

end UnimodalityKernel
