module

public import CertificateInitial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace OdaniUnimodal.Replay

open Set

noncomputable section

def AcceptedCell (m : Cell) : Prop :=
  ∃ (mi : List ℤ) (ms : List Segment) (pi : List ℤ) (ps : List Segment),
    checkCell m mi ms pi ps = true

theorem acceptedCell_finish {m : Cell} (hc : AcceptedCell m) :
    validMeta m = true ∧
    ∃ me pe, endpointPass m me pe = true ∧
      ∀ {β μ : ℝ}, β ∈ Icc (betaTick m.betaLo) (betaTick m.betaHi) →
      μ ∈ Icc (muTick m.lo) (muTick m.hi) →
      ∀ (minus : CellProfiles m (-1) β μ) (plus : CellProfiles m 1 β μ),
        CellBounds minus 1 (fun i => valueTick (coeff me i)) ∧
        CellBounds plus 1 (fun i => valueTick (coeff pe i)) := by
  obtain ⟨mi,ms,pi,ps,h⟩ := hc
  unfold checkCell at h
  split at h
  · rename_i hi
    simp only [Bool.and_eq_true] at hi
    obtain ⟨⟨hm,hmi⟩,hpi⟩ := hi
    refine ⟨hm,?_⟩
    cases hrm : runChunk m (-1) ms (0,mi) with
    | none => rw [hrm] at h; contradiction
    | some em =>
      obtain ⟨tm,me⟩ := em
      cases hrp : runChunk m 1 ps (0,pi) with
      | none => rw [hrm,hrp] at h; contradiction
      | some ep =>
        obtain ⟨tp,pe⟩ := ep
        rw [hrm,hrp] at h
        change (decide (tm=T ∧ tp=T) && endpointPass m me pe)=true at h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨⟨rfl,rfl⟩,he⟩ := h
        refine ⟨me,pe,he,?_⟩
        intro β μ hb hμ minus plus
        have h₁ := runChunk_sound minus hm hb hμ hrm (initialCheck_sound minus hm hb hmi)
        have h₂ := runChunk_sound plus hm hb hμ hrp (initialCheck_sound plus hm hb hpi)
        unfold StateBounds at h₁ h₂
        simpa only [timeTick_top] using And.intro h₁ h₂
  · contradiction

structure EndpointLimits where
  firstLower : ℝ
  firstUpper : ℝ
  leftMismatchUpper : ℝ
  rightMismatchLower : ℝ
  secondLower : ℝ

def limits (minus plus : List ℤ) : EndpointLimits where
  firstLower := valueTick (coeff plus 4-coeff minus 5)
  firstUpper := valueTick (coeff plus 5-coeff minus 4)
  leftMismatchUpper := valueTick (coeff plus 2-coeff minus 2)
  rightMismatchLower := valueTick (coeff plus 3-coeff minus 3)
  secondLower := valueTick (coeff plus 6-coeff minus 6)

def cellRadius (m : Cell) : ℝ :=
  max (muTick (midpoint m)-muTick m.lo) (muTick m.hi-muTick (midpoint m))

def firstCap (b : EndpointLimits) : ℝ := max |b.firstLower| |b.firstUpper|

private theorem valueTick_sub (i j : ℤ) : valueTick (i-j) = valueTick i-valueTick j := by
  simp only [valueTick,Int.cast_sub,sub_div]

private theorem muTick_sub (i j : ℤ) : muTick (i-j) = muTick i-muTick j := by
  simp only [muTick,Int.cast_sub,sub_div]

theorem midpoint_distance {m : Cell} {μ : ℝ} (hμ : μ ∈ Icc (muTick m.lo) (muTick m.hi)) :
    |μ-muTick (midpoint m)| ≤ cellRadius m := by
  apply abs_le.mpr
  have hl := le_max_left (muTick (midpoint m)-muTick m.lo) (muTick m.hi-muTick (midpoint m))
  have hr := le_max_right (muTick (midpoint m)-muTick m.lo) (muTick m.hi-muTick (midpoint m))
  exact ⟨by unfold cellRadius; linarith [hμ.1],by unfold cellRadius; linarith [hμ.2]⟩

structure EndpointInequalities (m : Cell) (b : EndpointLimits) : Prop where
  leftGap : b.leftMismatchUpper + firstCap b*cellRadius m < 0
  rightGap : 0 < b.rightMismatchLower-firstCap b*cellRadius m
  inc : m.mode=0 → b.firstUpper < 0
  dec : m.mode=2 → 0 < b.firstLower
  trans : m.mode=1 → 0 < b.secondLower

private theorem abs_natAbs_cast (i j : ℤ) :
    ((Int.ofNat (max i.natAbs j.natAbs):ℤ):ℝ) = max |(i:ℝ)| |(j:ℝ)| := by
  simp only [Nat.cast_max,Int.ofNat_eq_natCast,Int.natCast_natAbs,Int.cast_max,Int.cast_abs]

theorem endpointPass_sound {m : Cell} {me pe : List ℤ} (he : endpointPass m me pe = true) :
    EndpointInequalities m (limits me pe) := by
  let il := coeff pe 4-coeff me 5
  let iu := coeff pe 5-coeff me 4
  let gl := coeff pe 2-coeff me 2
  let gu := coeff pe 3-coeff me 3
  let j := coeff pe 6-coeff me 6
  let d := Int.ofNat (max il.natAbs iu.natAbs)
  let k := max (midpoint m-m.lo) (m.hi-midpoint m)
  have hh : me.length=curveCount m ∧ pe.length=curveCount m ∧ il ≤ iu ∧
      0 < -gl*M-d*k ∧ 0 < gu*M-d*k ∧ 0 < (if m.mode=0 then -iu else if m.mode=2 then il else j) :=
    of_decide_eq_true he
  have hQ : 0 < (Q:ℝ) := by norm_num [Q]
  have hM : 0 < (M:ℝ) := by norm_num [M]
  have hcap : firstCap (limits me pe) = valueTick d := by
    unfold firstCap limits valueTick
    simp only [abs_div, abs_of_pos hQ, max_div_div_right hQ.le]
    rw [abs_natAbs_cast il iu]
  have hrad : cellRadius m = muTick k := by
    unfold cellRadius k
    rw [← muTick_sub,← muTick_sub]
    simp only [muTick, Int.cast_max, max_div_div_right hM.le]
  constructor
  · change valueTick gl + firstCap (limits me pe)*cellRadius m < 0
    rw [hcap,hrad]
    have h : (0:ℝ) < -(gl:ℝ)*(M:ℝ)-(d:ℝ)*(k:ℝ) := by exact_mod_cast hh.2.2.2.1
    unfold valueTick muTick
    apply (mul_lt_mul_iff_of_pos_right (mul_pos hQ hM)).mp
    rw [zero_mul]
    field_simp
    linarith
  · change 0 < valueTick gu - firstCap (limits me pe)*cellRadius m
    rw [hcap,hrad]
    have h : (0:ℝ) < (gu:ℝ)*(M:ℝ)-(d:ℝ)*(k:ℝ) := by exact_mod_cast hh.2.2.2.2.1
    unfold valueTick muTick
    apply (mul_lt_mul_iff_of_pos_right (mul_pos hQ hM)).mp
    rw [zero_mul]
    field_simp
    linarith
  · intro hm
    have hi := hh.2.2.2.2.2
    rw [ite_eq_left hm, neg_pos] at hi
    exact div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hi) hQ
  · intro hm
    have hi := hh.2.2.2.2.2
    rw [ite_eq_right (by omega : m.mode ≠ 0), ite_eq_left hm] at hi
    exact div_pos (Int.cast_pos.mpr hi) hQ
  · intro hm
    have hi := hh.2.2.2.2.2
    rw [ite_eq_right (by omega : m.mode ≠ 0), ite_eq_right (by omega : m.mode ≠ 2)] at hi
    exact div_pos (Int.cast_pos.mpr hi) hQ

structure EndpointEnclosures {m : Cell} {β μ : ℝ} (minus : CellProfiles m (-1) β μ)
    (plus : CellProfiles m 1 β μ) (b : EndpointLimits) : Prop where
  first : b.firstLower ≤ plus.main.r.val 1-minus.main.r.val 1 ∧
    plus.main.r.val 1-minus.main.r.val 1 ≤ b.firstUpper
  leftMismatch : plus.lowerMidpoint.u.val 1-minus.lowerMidpoint.u.val 1 ≤ b.leftMismatchUpper
  rightMismatch : b.rightMismatchLower ≤ plus.upperMidpoint.u.val 1-minus.upperMidpoint.u.val 1
  second : m.mode=1 → b.secondLower ≤ plus.main.s.val 1-minus.main.s.val 1

theorem acceptedCell_enclosure {m : Cell} (hc : AcceptedCell m) :
    validMeta m = true ∧ ∃ b : EndpointLimits, EndpointInequalities m b ∧
      ∀ {β μ : ℝ}, β ∈ Icc (betaTick m.betaLo) (betaTick m.betaHi) →
      μ ∈ Icc (muTick m.lo) (muTick m.hi) →
      ∀ (minus : CellProfiles m (-1) β μ) (plus : CellProfiles m 1 β μ),
        EndpointEnclosures minus plus b := by
  obtain ⟨hm,me,pe,he,hbounds⟩ := acceptedCell_finish hc
  refine ⟨hm,limits me pe,endpointPass_sound he,?_⟩
  intro β μ hb hμ minus plus
  obtain ⟨hf,hg⟩ := hbounds hb hμ minus plus
  constructor
  · change valueTick (coeff pe 4-coeff me 5) ≤ _ ∧ _ ≤ valueTick (coeff pe 5-coeff me 4)
    exact ⟨valueTick_sub _ _ ▸ sub_le_sub hg.firstLower hf.firstUpper,
      valueTick_sub _ _ ▸ sub_le_sub hg.firstUpper hf.firstLower⟩
  · have h₁ := hg.lowerAmplitude
    have h₂ := hf.lowerAmplitude
    simp only [Int.cast_one, one_mul, sub_nonneg] at h₁
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_nonneg, sub_nonpos] at h₂
    change _ ≤ valueTick (coeff pe 2-coeff me 2)
    rw [valueTick_sub]
    exact sub_le_sub h₁ h₂
  · have h₁ := hg.upperAmplitude
    have h₂ := hf.upperAmplitude
    simp only [Int.cast_one, neg_one_mul, neg_nonneg, sub_nonpos] at h₁
    simp only [Int.cast_neg, Int.cast_one, neg_neg, one_mul, sub_nonneg] at h₂
    change valueTick (coeff pe 3-coeff me 3) ≤ _
    rw [valueTick_sub]
    exact sub_le_sub h₁ h₂
  · intro hm
    have h₁ := hg.secondOneSided hm
    have h₂ := hf.secondOneSided hm
    simp only [Int.cast_one, neg_one_mul, neg_nonneg, sub_nonpos] at h₁
    simp only [Int.cast_neg, Int.cast_one, neg_neg, one_mul, sub_nonneg] at h₂
    change valueTick (coeff pe 6-coeff me 6) ≤ _
    rw [valueTick_sub]
    exact sub_le_sub h₁ h₂

#print axioms acceptedCell_finish
#print axioms endpointPass_sound
#print axioms acceptedCell_enclosure

end

end OdaniUnimodal.Replay
