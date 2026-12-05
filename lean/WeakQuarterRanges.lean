import WeakPackedResidual
import Mathlib.Algebra.Ring.Parity

set_option Elab.async false
set_option maxHeartbeats 700000

namespace UnimodalityKernel

open UnimodalityWeak

def quarterFactor : ℕ := 2^12
def quarterScale : ℕ := dataScale*quarterFactor

def scaledTermAbs (t : IntTerm) : ℕ := t.coeff.natAbs*2^(12-t.k)
def quarterMass (p : Terms) : ℕ := (p.map scaledTermAbs).sum

private def groundTerm (t : IntTerm) : Bool := t.i==0 && t.j==0 && t.k==0

def quarterCenter (p : Terms) : ℤ :=
  ((p.filter groundTerm).map IntTerm.coeff).sum*Int.ofNat quarterFactor

def quarterTail (p : Terms) : Terms := p.filter fun t => !groundTerm t

private theorem abs_term_half {t : IntTerm} {x y z : ℝ}
    (hk : t.k≤12) (hx : |x|≤1) (hy : |y|≤1) (hz : |z|≤1/2) :
    |termValue x y z t| * (quarterFactor:ℝ)≤(scaledTermAbs t:ℝ) := by
  have h₁ : |x|^t.i≤1 := pow_le_one₀ (abs_nonneg _) hx
  have h₂ : |y|^t.j≤1 := pow_le_one₀ (abs_nonneg _) hy
  have h₃ : |z|^t.k≤(1/2:ℝ)^t.k := pow_le_pow_left₀ (abs_nonneg _) hz _
  have hc : |(t.coeff:ℝ)|=(t.coeff.natAbs:ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [termValue,abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow,hc]
  calc
    _ ≤ (t.coeff.natAbs:ℝ)*1*1*(1/2:ℝ)^t.k*(quarterFactor:ℝ) := by gcongr
    _ = (scaledTermAbs t:ℝ) := by
      have he : (2:ℝ)^12=2^t.k*2^(12-t.k) := by
        rw [← pow_add,show t.k+(12-t.k)=12 by omega]
      simp only [scaledTermAbs,quarterFactor,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [he,div_pow,one_pow]
      field_simp

theorem abs_terms_half {p : Terms} {x y z : ℝ} (hd : ∀ t∈p, t.k≤12)
    (hx : |x|≤1) (hy : |y|≤1) (hz : |z|≤1/2) :
    |termsValue p x y z| * (quarterFactor:ℝ)≤(quarterMass p:ℝ) := by
  induction p with
  | nil => simp [termsValue,quarterMass]
  | cons t p ih =>
    simp only [termsValue,quarterMass,List.map_cons,List.sum_cons,Nat.cast_add]
    have ht := abs_term_half (hd t List.mem_cons_self) hx hy hz
    have hs := ih (fun s hs => hd s (List.mem_cons_of_mem _ hs))
    calc
      _ ≤ (|termValue x y z t| + |termsValue p x y z|)*(quarterFactor:ℝ) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
      _ ≤ _ := by rw [add_mul]; exact add_le_add ht hs

private theorem quarter_split (p : Terms) (x y z : ℝ) :
    termsValue p x y z=
      ((((p.filter groundTerm).map IntTerm.coeff).sum:ℤ):ℝ)+termsValue (quarterTail p) x y z := by
  induction p with
  | nil => simp [termsValue,quarterTail]
  | cons a p ih =>
    by_cases ha : groundTerm a=true
    · have h : a.i=0 ∧ a.j=0 ∧ a.k=0 := by
        simp only [groundTerm,Bool.and_eq_true,beq_iff_eq] at ha
        exact ⟨ha.1.1,ha.1.2,ha.2⟩
      simp only [termsValue,List.map_cons,List.sum_cons] at ih ⊢
      simp [ha,quarterTail,termValue,h.1,h.2.1,h.2.2] at ih ⊢
      linarith
    · have hh : groundTerm a=false := Bool.eq_false_iff.mpr ha
      simp [termsValue,quarterTail,hh]
      simp [termsValue,quarterTail] at ih
      rw [ih]
      ring

theorem quarter_terms_range {p : Terms} {x y z : ℝ} (hd : ∀ t∈p, t.k≤12)
    (hx : |x|≤1) (hy : |y|≤1) (hz : |z|≤1/2) :
    (quarterCenter p:ℝ)-(quarterMass (quarterTail p):ℝ) ≤ termsValue p x y z*(quarterFactor:ℝ) ∧
      termsValue p x y z*(quarterFactor:ℝ) ≤ (quarterCenter p:ℝ)+(quarterMass (quarterTail p):ℝ) := by
  have h := abs_terms_half (p:=quarterTail p) (fun t ht => hd t (List.mem_of_mem_filter ht)) hx hy hz
  rw [← abs_of_nonneg (show (0:ℝ)≤quarterFactor from Nat.cast_nonneg' _),← abs_mul] at h
  rw [quarter_split p x y z,quarterCenter,Int.cast_mul,add_mul]
  simp only [Int.ofNat_eq_natCast,Int.cast_natCast]
  have hs := abs_le.mp h
  constructor <;> linarith [hs.1,hs.2]

def quarterLowerOK (p : Terms) : Bool :=
  decide (923*(quarterScale:ℤ) ≤ 1000*(quarterCenter p-(quarterMass (quarterTail p):ℤ)))

def quarterAbsOK (ceiling : ℕ) (p : Terms) : Bool :=
  decide (1000*quarterMass p≤ceiling*quarterScale)

def candidateQuarterPass (c : CellData) : Bool :=
  quarterLowerOK (tensorTerms c.u) && quarterAbsOK 777 (tensorTerms c.p) &&
    quarterAbsOK 298 (tensorTerms c.z) && quarterAbsOK 188 (tensorTerms c.w)

noncomputable def realCandidate (p : Tensor) (x y z : ℝ) : ℝ :=
  tensorValue p x y z/(dataScale:ℝ)

private theorem normalize_quarter_lower {e : ℝ}
    (h : (923:ℝ)*(quarterScale:ℝ)≤1000*e*(quarterFactor:ℝ)) :
    (923/1000:ℝ)≤e/(dataScale:ℝ) := by
  norm_num [quarterScale,quarterFactor,dataScale] at h ⊢
  linarith

private theorem candidate_quarter_lower {p : Tensor} {x y z : ℝ}
    (hdeg : TensorBox p 8 3 12) (h : quarterLowerOK (tensorTerms p)=true)
    (hx : |x|≤1) (hy : |y|≤1) (hz : |z|≤1/2) :
    (923/1000:ℝ)≤realCandidate p x y z := by
  have hb := (quarter_terms_range (fun t ht => (tensorTerms_degree hdeg t ht).2.2) hx hy hz).1
  rw [tensorTerms_eval] at hb
  apply normalize_quarter_lower
  have hR : (923:ℝ)*(quarterScale:ℝ)≤
      1000*((quarterCenter (tensorTerms p):ℝ)-(quarterMass (quarterTail (tensorTerms p)):ℝ)) := by
    exact_mod_cast (of_decide_eq_true h)
  nlinarith only [hR,hb]

private theorem candidate_quarter_abs {p : Tensor} {x y z : ℝ} {c : ℕ}
    (hdeg : TensorBox p 8 3 12) (h : quarterAbsOK c (tensorTerms p)=true)
    (hx : |x|≤1) (hy : |y|≤1) (hz : |z|≤1/2) :
    |realCandidate p x y z|≤(c:ℝ)/1000 := by
  have hb := abs_terms_half (fun t ht => (tensorTerms_degree hdeg t ht).2.2) hx hy hz
  rw [tensorTerms_eval] at hb
  have hR : (1000:ℝ)*(quarterMass (tensorTerms p):ℝ)≤(c:ℝ)*(quarterScale:ℝ) := by
    exact_mod_cast (of_decide_eq_true h)
  unfold realCandidate
  rw [abs_div,abs_of_pos (by norm_num [dataScale] : 0<(dataScale:ℝ))]
  norm_num [quarterScale,quarterFactor,dataScale] at hb hR ⊢
  linarith

theorem candidateQuarter_sound {c : CellData} (hs : cellShape c=true) (h : candidateQuarterPass c=true)
    {x y z : ℝ} (hx : |x|≤1) (hy : |y|≤1) (hz : |z|≤1/2) :
    (923/1000:ℝ)≤realCandidate c.u x y z ∧
      |realCandidate c.p x y z|≤777/1000 ∧
      |realCandidate c.z x y z|≤298/1000 ∧
      |realCandidate c.w x y z|≤188/1000 := by
  simp only [candidateQuarterPass,Bool.and_eq_true] at h
  obtain ⟨hU,hP,hZ,hW⟩ := cellBoxes hs
  refine ⟨candidate_quarter_lower hU h.1.1.1 hx hy hz,?_,?_,?_⟩
  · exact candidate_quarter_abs hP h.1.1.2 hx hy hz
  · exact candidate_quarter_abs hZ h.1.2 hx hy hz
  · exact candidate_quarter_abs hW h.2 hx hy hz

def reflectedTerms (p : Terms) : Terms :=
  p.map fun t => {t with i := 0, coeff := if t.k%2=0 then 2*t.coeff else 0}

theorem reflected_terms_eval (p : Terms) (y z : ℝ) :
    termsValue (reflectedTerms p) 1 y z=termsValue p 1 y z+termsValue p 1 y (-z) := by
  induction p with
  | nil => simp [termsValue,reflectedTerms]
  | cons t p ih =>
    have ht : termValue (1:ℝ) y z ({t with i := 0, coeff := if t.k%2=0 then 2*t.coeff else 0}) =
        termValue 1 y z t+termValue 1 y (-z) t := by
      by_cases he : t.k%2=0
      · have hh : Even t.k := Nat.even_iff.mpr he
        simp [termValue,he,hh.neg_pow]
        ring
      · have hh : Odd t.k := Nat.odd_iff.mpr (by omega)
        simp [termValue,he,hh.neg_pow]
    change termValue (1:ℝ) y z _ + termsValue (reflectedTerms p) 1 y z =
      (termValue 1 y z t+termsValue p 1 y z)+(termValue 1 y (-z) t+termsValue p 1 y (-z))
    rw [ht,ih]
    ring

def endpointQuarterPass (c : CellData) : Bool :=
  let p := reflectedTerms (tensorTerms c.w)
  let a := quarterCenter p
  let b := (quarterMass (quarterTail p):ℤ)
  decide (-(137:ℤ)*(quarterScale:ℤ)≤1000*(a-b) ∧ 1000*(a+b)≤-(73:ℤ)*(quarterScale:ℤ))

theorem endpointQuarter_sound {c : CellData} (hs : cellShape c=true) (h : endpointQuarterPass c=true)
    {y z : ℝ} (hy : |y|≤1) (hz : |z|≤1/2) :
    -(137/1000:ℝ)≤realCandidate c.w 1 y z+realCandidate c.w 1 y (-z) ∧
      realCandidate c.w 1 y z+realCandidate c.w 1 y (-z)≤-(73/1000:ℝ) := by
  let p := reflectedTerms (tensorTerms c.w)
  have hd t (ht : t∈p) : t.k≤12 := by
    obtain ⟨s,hs',rfl⟩ := List.mem_map.mp ht
    exact (tensorTerms_degree (cellBoxes hs).2.2.2 s hs').2.2
  obtain ⟨hl,hu⟩ := quarter_terms_range hd (show |(1:ℝ)|≤1 by norm_num) hy hz
  have hR₀ : -(137:ℝ)*(quarterScale:ℝ)≤
      1000*((quarterCenter p:ℝ)-(quarterMass (quarterTail p):ℝ)) := by
    exact_mod_cast (of_decide_eq_true h).1
  have hR₁ : 1000*((quarterCenter p:ℝ)+(quarterMass (quarterTail p):ℝ))≤-(73:ℝ)*(quarterScale:ℝ) := by
    exact_mod_cast (of_decide_eq_true h).2
  change _ ≤ termsValue (reflectedTerms (tensorTerms c.w)) 1 y z * _ at hl
  change termsValue (reflectedTerms (tensorTerms c.w)) 1 y z * _ ≤ _ at hu
  rw [reflected_terms_eval,tensorTerms_eval,tensorTerms_eval] at hl hu
  unfold realCandidate
  norm_num [quarterScale,quarterFactor,dataScale] at *
  constructor <;> linarith only [hl,hu,hR₀,hR₁]

#print axioms candidateQuarter_sound
#print axioms endpointQuarter_sound

end UnimodalityKernel
