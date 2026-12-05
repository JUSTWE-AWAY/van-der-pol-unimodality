module

public import UnimodalInteger
public import Mathlib.Data.Real.Basic

@[expose] public section

namespace OdaniUnimodal.Replay

private theorem cover_cons {a b upper here : ℤ} {c : Cell} {cs : List Cell}
    (h : coverWalk a b upper (c::cs) here = true) :
    here = c.lo ∧ modePass c a b = true ∧ coverWalk a b upper cs c.hi = true := by
  simp only [coverWalk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  exact h.2

/-- A verified integer-tick cover encloses every real parameter between its
endpoints. The backward selection includes the right endpoint of each cell. -/
theorem coverWalk_backward {cells : List Cell} {a b upper here : ℤ} {x : ℝ}
    (h : coverWalk a b upper cells here = true)
    (hlo : (here : ℝ) < x) (hhi : x ≤ (upper : ℝ)) :
    ∃ c ∈ cells, (c.lo : ℝ) < x ∧ x ≤ (c.hi : ℝ) ∧ modePass c a b = true := by
  induction cells generalizing here with
  | nil =>
    have he : here = upper := of_decide_eq_true h
    rw [he] at hlo
    exact False.elim ((not_le_of_gt hlo) hhi)
  | cons c cs ih =>
    obtain ⟨hclo, hcm, hrest⟩ := cover_cons h
    rcases le_or_gt x (c.hi : ℝ) with hle | hgt
    · exact ⟨c, List.mem_cons_self, by simpa only [hclo] using hlo, hle, hcm⟩
    · obtain ⟨p, hp, hp0, hp1, hm⟩ := ih hrest hgt
      exact ⟨p, List.mem_cons_of_mem _ hp, hp0, hp1, hm⟩

/-- Forward selection includes each left endpoint. The two forms allow the
adjacent strict flank signs to meet the transition band without assuming that
the transition cell has a first-variation sign at its endpoints. -/
theorem coverWalk_forward {cells : List Cell} {a b upper here : ℤ} {x : ℝ}
    (h : coverWalk a b upper cells here = true)
    (hlo : (here : ℝ) ≤ x) (hhi : x < (upper : ℝ)) :
    ∃ c ∈ cells, (c.lo : ℝ) ≤ x ∧ x < (c.hi : ℝ) ∧ modePass c a b = true := by
  induction cells generalizing here with
  | nil =>
    have he : here = upper := of_decide_eq_true h
    rw [he] at hlo
    exact False.elim ((not_le_of_gt hhi) hlo)
  | cons c cs ih =>
    obtain ⟨hclo, hcm, hrest⟩ := cover_cons h
    rcases le_or_gt (c.hi : ℝ) x with hle | hgt
    · obtain ⟨p, hp, hp0, hp1, hm⟩ := ih hrest hle
      exact ⟨p, List.mem_cons_of_mem _ hp, hp0, hp1, hm⟩
    · exact ⟨c, List.mem_cons_self, by simpa only [hclo] using hlo, hgt, hcm⟩

theorem mode_before {c : Cell} {a b : ℤ} (hab : a < b)
    (hc : modePass c a b = true) (hl : c.lo < a) : c.mode = 0 := by
  unfold modePass at hc
  split at hc
  · exact of_decide_eq_true hc
  · split at hc
    · rename_i hb
      exact False.elim (not_le_of_gt (hl.trans hab) hb)
    · have he : a ≤ c.lo ∧ c.hi ≤ b ∧ c.mode = 1 := of_decide_eq_true hc
      exact False.elim (not_le_of_gt hl he.1)

theorem mode_after {c : Cell} {a b : ℤ} (hab : a < b)
    (hc : modePass c a b = true) (hr : b < c.hi) : c.mode = 2 := by
  unfold modePass at hc
  split at hc
  · rename_i ha
    exact False.elim (not_le_of_gt (hab.trans hr) ha)
  · split at hc
    · exact of_decide_eq_true hc
    · have he : a ≤ c.lo ∧ c.hi ≤ b ∧ c.mode = 1 := of_decide_eq_true hc
      exact False.elim (not_le_of_gt hr he.2.1)

theorem mode_between {c : Cell} {a b : ℤ}
    (hc : modePass c a b = true) (hl : a < c.hi) (hr : c.lo < b) : c.mode = 1 := by
  unfold modePass at hc
  split at hc
  · rename_i he
    exact False.elim (not_le_of_gt hl he)
  · split at hc
    · rename_i he
      exact False.elim (not_le_of_gt hr he)
    · have he : a ≤ c.lo ∧ c.hi ≤ b ∧ c.mode = 1 := of_decide_eq_true hc
      exact he.2.2

theorem coverPass_left {cells : List Cell} {lower upper a b : ℤ} {x : ℝ}
    (h : coverPass lower upper a b cells = true)
    (hx : (lower : ℝ) < x) (ha : x ≤ (a : ℝ)) (hu : x ≤ (upper : ℝ)) :
    ∃ c ∈ cells, c.mode = 0 ∧ (c.lo : ℝ) ≤ x ∧ x ≤ (c.hi : ℝ) := by
  simp only [coverPass, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨c, hc, cl, cr, cm⟩ := coverWalk_backward h.2 hx hu
  have hl : c.lo < a := by exact_mod_cast cl.trans_le ha
  exact ⟨c, hc, mode_before h.1.2.1 cm hl, cl.le, cr⟩

theorem coverPass_middle {cells : List Cell} {lower upper a b : ℤ} {x : ℝ}
    (h : coverPass lower upper a b cells = true)
    (hx : (lower : ℝ) < x) (ha : (a : ℝ) < x) (hb : x < (b : ℝ)) (hu : x ≤ (upper : ℝ)) :
    ∃ c ∈ cells, c.mode = 1 ∧ (c.lo : ℝ) ≤ x ∧ x ≤ (c.hi : ℝ) := by
  simp only [coverPass, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨c, hc, cl, cr, cm⟩ := coverWalk_backward h.2 hx hu
  have hl : a < c.hi := by exact_mod_cast ha.trans_le cr
  have hr : c.lo < b := by exact_mod_cast cl.trans hb
  exact ⟨c, hc, mode_between cm hl hr, cl.le, cr⟩

theorem coverPass_right {cells : List Cell} {lower upper a b : ℤ} {x : ℝ}
    (h : coverPass lower upper a b cells = true)
    (hx : (lower : ℝ) ≤ x) (hb : (b : ℝ) ≤ x) (hu : x < (upper : ℝ)) :
    ∃ c ∈ cells, c.mode = 2 ∧ (c.lo : ℝ) ≤ x ∧ x ≤ (c.hi : ℝ) := by
  simp only [coverPass, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨c, hc, cl, cr, cm⟩ := coverWalk_forward h.2 hx hu
  have hr : b < c.hi := by exact_mod_cast hb.trans_lt cr
  exact ⟨c, hc, mode_after h.1.2.1 cm hr, cl, cr.le⟩

#print axioms coverPass_left
#print axioms coverPass_middle
#print axioms coverPass_right

end OdaniUnimodal.Replay
