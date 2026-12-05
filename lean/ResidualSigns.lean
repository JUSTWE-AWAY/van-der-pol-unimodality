module

public import ResidualScaling
import Mathlib.Tactic.Positivity

@[expose] public section

namespace OdaniUnimodal.Replay

theorem length_add_le {p q : Poly} {n : ℕ}
    (hp : p.length ≤ n) (hq : q.length ≤ n) : (add p q).length ≤ n := by
  induction p generalizing q n with
  | nil => exact hq
  | cons a p ih =>
    cases q with
    | nil => exact hp
    | cons b q =>
      simp only [add, List.length_cons] at hp hq ⊢
      have h := ih (n := n-1) (q := q) (by omega) (by omega)
      omega

theorem eval_signed_rows {p : Poly} {n : ℕ} {want : ℤ} {x : ℝ}
    (hp : p.length ≤ n+1) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (horacle : ∀ row ∈ rowsSpec n, 0 ≤ want*dot row p) :
    0 ≤ (want : ℝ)*evalPoly p x := by
  rw [← eval_scale]
  apply evalPoly_nonneg_of_weights (n := n)
  · simpa [scale] using hp
  · exact hx
  · exact hx1
  · intro v hv
    obtain ⟨row, hrow, rv⟩ := List.mem_map.mp hv
    rw [← rv, dot_scale_right]
    exact horacle row hrow

theorem signed_eval {p : Poly} {n : ℕ} {want : ℤ} {x : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (h : signed want (rowsSpec n) p = true) :
    0 ≤ (want : ℝ)*evalPoly p x := by
  simp only [signed, Bool.and_eq_true, decide_eq_true_eq, rowsSpec_length] at h
  apply eval_signed_rows h.1 hx hx1
  intro row hrow
  exact of_decide_eq_true (List.all_eq_true.mp h.2 _ (List.mem_map.mpr ⟨row,hrow,rfl⟩))

theorem zip_weights {α : Type} (f : ℤ → ℤ → α) (rows : List Poly) (p q : Poly) :
    List.zipWith f (applyWeights rows p) (applyWeights rows q) =
      rows.map (fun row => f (dot row p) (dot row q)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change f (dot r p) (dot r q) :: List.zipWith f (applyWeights rs p) (applyWeights rs q) = _
    rw [ih]
    rfl

theorem speed_residual_sound {t h beta sigma want ml mh : ℤ} {v : Poly} {m x : ℝ}
    (hh : 0 < h) (hv : v.length ≤ 9) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hml : (ml:ℝ) ≤ m) (hmh : m ≤ (mh:ℝ))
    (hcheck : uCheck (space t h) h beta sigma want ml mh v = true) :
    0 < scaledValue v x ∧ 0 ≤ (want:ℝ) *
      OdaniCompact.shootResidual (forceU beta sigma m) (localTime t h x)
        (scaledValue v x) (scaledDeriv v h x) := by
  let base := (uNumerators (space t h) h beta sigma v).1
  let slope := (uNumerators (space t h) h beta sigma v).2
  change (positive v && decide (base.length ≤ 17 ∧ slope.length ≤ 17) &&
    (List.zipWith (fun c d => decide (0 ≤ want*(c+ml*d) ∧ 0 ≤ want*(c+mh*d)))
      (applyWeights weights16 base) (applyWeights weights16 slope)).all id) = true at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hcheck
  obtain ⟨hpos, hbase, hd, htest⟩ := hcheck
  rw [weights16_eq, zip_weights, List.all_map] at htest
  have horacle (row : Poly) (hrow : row ∈ rowsSpec 16) :
      0 ≤ want*(dot row base+ml*dot row slope) ∧
        0 ≤ want*(dot row base+mh*dot row slope) :=
    of_decide_eq_true (List.all_eq_true.mp htest row hrow)
  have hAffine (m' : ℤ) (hω : ∀ row ∈ rowsSpec 16, 0 ≤ want*(dot row base+m'*dot row slope)) :
      0 ≤ (want : ℝ) * (evalPoly base x+(m' : ℝ)*evalPoly slope x) := by
    have hlen : (add base (scale m' slope)).length ≤ 17 :=
      length_add_le hbase (by simpa [scale] using hd)
    have hh' := eval_signed_rows (n := 16) (want := want) hlen hx hx1 (by
      intro row hrow
      rw [dot_add_right, dot_scale_right]
      exact hω row hrow)
    simpa only [eval_add, eval_scale] using hh'
  have hleft := hAffine ml fun row hrow => (horacle row hrow).1
  have hright := hAffine mh fun row hrow => (horacle row hrow).2
  have hl : 0 ≤ (want : ℝ)*evalPoly base x+(ml:ℝ)*((want:ℝ)*evalPoly slope x) := by
    simpa only [mul_add, mul_left_comm (want:ℝ)] using hleft
  have hr : 0 ≤ (want : ℝ)*evalPoly base x+(mh:ℝ)*((want:ℝ)*evalPoly slope x) := by
    simpa only [mul_add, mul_left_comm (want:ℝ)] using hright
  have hμ := OdaniCompact.affine_nonneg_of_endpoints hml hmh hl hr
  have hM : 0 ≤ (want:ℝ)*(evalPoly base x+m*evalPoly slope x) := by
    simpa only [mul_add, mul_left_comm (want:ℝ)] using hμ
  have hscale : 0 < ((h : ℝ)*(X : ℝ)*(T : ℝ)^5*(M : ℝ)*(Q : ℝ)^2) := by
    have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
    norm_num [T, X, M, Q]
    positivity
  have hEq := uNumerators_eval (t:=t) (h:=h) (beta:=beta) (sigma:=sigma) (v:=v) (mu:=m) (x:=x) hh.ne'
  change evalPoly base x + m*evalPoly slope x = _ at hEq
  rw [hEq, mul_left_comm (want:ℝ)] at hM
  exact ⟨div_pos (positive_sound hv hx hx1 hpos) (by norm_num [Q]),
    nonneg_of_mul_nonneg_right hM hscale⟩

theorem first_residual_signed_sound {t h beta sigma want : ℤ} {w ul uh : Poly} {x : ℝ}
    (hh : 0 < h) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hcheck : rCheck (space t h) h beta sigma want w ul uh = true) :
    ∀ u ∈ [ul,uh], 0 ≤ (want:ℝ) *
      OdaniUnimodal.firstResidual (localTime t h x) (scaledValue u x)
        (forceR beta sigma (localTime t h x)) (scaledValue w x) (scaledDeriv w h x) := by
  intro u hm
  have hu : signed want weights24 (rNumerator (space t h) h beta sigma w (mul u u)) = true := by
    simp only [rCheck, Bool.and_eq_true] at hcheck
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hcheck.1
    · exact hcheck.2
  rw [weights24_eq] at hu
  have hnum := signed_eval hx hx1 hu
  rw [rNumerator_eval (x:=x) hh.ne', mul_left_comm (want:ℝ)] at hnum
  have hscale : 0 < ((h:ℝ)*(X:ℝ)*(T:ℝ)^4*(Q:ℝ)^3) := by
    have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
    norm_num [X, T, Q]
    positivity
  exact nonneg_of_mul_nonneg_right hnum hscale

#print axioms speed_residual_sound
#print axioms first_residual_signed_sound

end OdaniUnimodal.Replay
