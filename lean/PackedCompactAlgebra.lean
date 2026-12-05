module

public import PackedCompactCore
public import CompactDigitLemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 700000

namespace OdaniUnimodal.Replay

open CompactDigits

def polynomialMass (p : Poly) : ℕ := (p.map Int.natAbs).sum

private theorem mass_nonzero_head {p : Poly} {a : ℤ} (h : a∈p) : a.natAbs≤polynomialMass p := by
  induction p with
  | nil => simp at h
  | cons b p ih =>
    rcases List.mem_cons.mp h with rfl|h'
    · exact Nat.le_add_right _ _
    · exact (ih h').trans (Nat.le_add_left _ _)

private theorem mass_add (p q : Poly) : polynomialMass (add p q)≤polynomialMass p+polynomialMass q := by
  induction p generalizing q with
  | nil => simp [add,polynomialMass]
  | cons a p ih =>
    cases q with
    | nil => simp [add,polynomialMass]
    | cons b q =>
      rw [show add (a::p) (b::q)=(a+b)::add p q from rfl]
      change (a+b).natAbs+polynomialMass (add p q)≤a.natAbs+polynomialMass p+(b.natAbs+polynomialMass q)
      have hb := Int.natAbs_add_le a b
      have hh := ih q
      omega

private theorem mass_scale (c : ℤ) (p : Poly) : polynomialMass (scale c p)=c.natAbs*polynomialMass p := by
  induction p with
  | nil => simp [scale,polynomialMass]
  | cons a p ih =>
    change (c*a).natAbs+polynomialMass (scale c p)=c.natAbs*(a.natAbs+polynomialMass p)
    rw [Int.natAbs_mul,ih,Nat.mul_add]

private theorem mass_mul (p q : Poly) : polynomialMass (mul p q)≤polynomialMass p*polynomialMass q := by
  induction p with
  | nil => simp [mul,polynomialMass]
  | cons a p ih =>
    cases p with
    | nil => simpa [mul,polynomialMass] using (mass_scale a q).le
    | cons b p =>
      rw [show mul (a::b::p) q=add (scale a q) (0::mul (b::p) q) from rfl]
      apply (mass_add _ _).trans
      rw [mass_scale]
      change a.natAbs*polynomialMass q+(0+polynomialMass (mul (b::p) q))≤
        (a.natAbs+polynomialMass (b::p))*polynomialMass q
      rw [zero_add,Nat.add_mul]
      exact Nat.add_le_add_left ih _

private theorem length_add (p q : Poly) : (add p q).length≤max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q =>
      change (add p q).length+1≤max (p.length+1) (q.length+1)
      have h := ih q
      omega

private theorem length_mul (p q : Poly) : (mul p q).length≤p.length+q.length-1 := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    cases p with
    | nil => simp [mul,scale]
    | cons b p =>
      rw [show mul (a::b::p) q=add (scale a q) (0::mul (b::p) q) from rfl]
      apply (length_add _ _).trans
      simp only [scale,List.length_map,List.length_cons]
      simp only [List.length_cons] at ih
      omega

private theorem eval_input (p : Poly) : (PackedPoly.input p).value=encodeDigits packBase p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change a+packBase*(PackedPoly.input p).value=a+packBase*encodeDigits packBase p
    rw [ih]

private theorem eval_add (p q : Poly) :
    encodeDigits packBase (add p q)=encodeDigits packBase p+encodeDigits packBase q := by
  induction p generalizing q with
  | nil => simp [add,encodeDigits]
  | cons a p ih =>
    cases q with
    | nil => simp [add,encodeDigits]
    | cons b q =>
      simp only [add,encodeDigits,ih]
      ring

private theorem eval_scale (c : ℤ) (p : Poly) :
    encodeDigits packBase (scale c p)=c*encodeDigits packBase p := by
  induction p with
  | nil => simp [scale,encodeDigits]
  | cons a p ih =>
    change c*a+packBase*encodeDigits packBase (scale c p)=c*(a+packBase*encodeDigits packBase p)
    rw [ih]
    ring

private theorem eval_mul (p q : Poly) :
    encodeDigits packBase (mul p q)=encodeDigits packBase p*encodeDigits packBase q := by
  induction p with
  | nil => simp [mul,encodeDigits]
  | cons a p ih =>
    cases p with
    | nil => simp [mul,eval_scale,encodeDigits]
    | cons b p =>
      rw [show mul (a::b::p) q=add (scale a q) (0::mul (b::p) q) from rfl,eval_add,eval_scale]
      simp only [encodeDigits,zero_add]
      rw [ih]
      simp only [encodeDigits]
      ring

structure PackedPoly.Sound (P : PackedPoly) (p : Poly) : Prop where
  val : P.value=encodeDigits packBase p
  norm : polynomialMass p≤P.mass
  len : p.length≤P.size

theorem PackedPoly.input_sound (p : Poly) : (PackedPoly.input p).Sound p :=
  ⟨eval_input p,le_rfl,le_rfl⟩

theorem PackedPoly.Sound.add {P Q : PackedPoly} {p q : Poly} (hp : P.Sound p) (hq : Q.Sound q) :
    (P.add Q).Sound (OdaniUnimodal.Replay.add p q) :=
  ⟨(congrArg₂ (·+·) hp.val hq.val).trans (eval_add p q).symm,
    (mass_add p q).trans (Nat.add_le_add hp.norm hq.norm),
    (length_add p q).trans (max_le_max hp.len hq.len)⟩

theorem PackedPoly.Sound.scale {P : PackedPoly} {p : Poly} (hp : P.Sound p) (c : ℤ) :
    (P.scale c).Sound (OdaniUnimodal.Replay.scale c p) :=
  ⟨(congrArg (c*·) hp.val).trans (eval_scale c p).symm,
    (mass_scale c p).le.trans (Nat.mul_le_mul_left _ hp.norm),
    by simpa [PackedPoly.scale,OdaniUnimodal.Replay.scale] using hp.len⟩

theorem PackedPoly.Sound.mul {P Q : PackedPoly} {p q : Poly} (hp : P.Sound p) (hq : Q.Sound q) :
    (P.mul Q).Sound (OdaniUnimodal.Replay.mul p q) :=
  ⟨(congrArg₂ (·*·) hp.val hq.val).trans (eval_mul p q).symm,
    (mass_mul p q).trans (Nat.mul_le_mul hp.norm hq.norm),
    (length_mul p q).trans (Nat.sub_le_sub_right (Nat.add_le_add hp.len hq.len) 1)⟩

private theorem compactLow_eq (z : ℤ) : compactLow z=centeredLow packBase z := rfl
private theorem base_ge : (2:ℤ)≤packBase := by decide +kernel
private theorem base_pos : 0<packBase := (by norm_num : (0:ℤ)<2).trans_le base_ge

private theorem neg_sum_zero (n : ℕ) : compactNegativeSum n 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlow : compactLow 0=0 := by
      rw [compactLow_eq]
      have hcap : 2*|(0:ℤ)|≤packBase-2 := by rw [abs_zero,mul_zero]; exact sub_nonneg.mpr base_ge
      simpa only [mul_zero,add_zero] using
        (centeredLow_split (d:=packBase) (l:=0) (h:=0) base_pos hcap)
    simp [compactNegativeSum,hlow,ih]

private theorem neg_sum_sound (p : Poly) (n : ℕ) (hlen : p.length≤n)
    (hcoeff : ∀ a∈p, 2*|a| ≤ packBase-2) :
    compactNegativeSum n (encodeDigits packBase p)=(p.map (min 0)).sum := by
  induction p generalizing n with
  | nil => exact neg_sum_zero n
  | cons a p ih =>
    cases n with
    | zero => simp at hlen
    | succ n =>
      have ha := hcoeff a List.mem_cons_self
      have he : compactLow (encodeDigits packBase (a::p))=a :=
        centeredLow_split base_pos ha
      have hx : (encodeDigits packBase (a::p)-a)/packBase=encodeDigits packBase p := by
        have H := centeredHigh_split (h:=encodeDigits packBase p) base_pos ha
        rw [centeredLow_split base_pos ha] at H
        exact H
      rw [compactNegativeSum,he]
      dsimp only
      rw [hx,ih n (by simpa using hlen)]
      · rfl
      · exact fun b hb => hcoeff b (List.mem_cons_of_mem _ hb)

theorem packedClip_sound {P : PackedPoly} {p : Poly} {want : ℤ}
    (hP : P.Sound p) (h : packedClip want P=true) : clipped want p = true := by
  have H := of_decide_eq_true h
  have hB : Int.ofNat packBase.toNat=packBase := Int.toNat_of_nonneg base_pos.le
  have hc (a : ℤ) (ha : a∈p) : 2*|want*a| ≤ packBase-2 := by
    have hN : (want*a).natAbs≤want.natAbs*P.mass := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ ((mass_nonzero_head ha).trans hP.norm)
    have hC : |want*a|≤Int.ofNat (want.natAbs*P.mass) := by
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr hN
    have hx := H.1
    have hbase := base_ge
    simp only [Int.ofNat_eq_natCast,Nat.cast_mul] at hC
    omega
  cases p with
  | nil => simp [clipped]
  | cons a p =>
    have hV : want*P.value = want*a+packBase*encodeDigits packBase (scale want p) := by
      rw [hP.val,← eval_scale]
      rfl
    have ha := hc a List.mem_cons_self
    have hlow : compactLow (want*P.value)=want*a := by
      rw [hV,compactLow_eq,centeredLow_split base_pos ha]
    have hhigh : (want*P.value-want*a)/packBase=encodeDigits packBase (scale want p) := by
      rw [hV]
      have hs := centeredHigh_split (h:=encodeDigits packBase (scale want p)) base_pos ha
      rwa [centeredLow_split base_pos ha] at hs
    have hsize : (scale want p).length≤P.size-1 := by
      simp only [scale,List.length_map]
      have hL := hP.len
      simp only [List.length_cons] at hL
      omega
    have hn := neg_sum_sound (scale want p) (P.size-1) hsize (fun b hb => by
      obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hb
      exact hc c (List.mem_cons_of_mem _ hc'))
    unfold packedClip at h
    have hs := (of_decide_eq_true h).2
    rw [hlow,hhigh,hn] at hs
    simpa [clipped,scale,List.map_map,Function.comp_def] using hs

#print axioms packedClip_sound

end OdaniUnimodal.Replay
