module

public import FastCompactCore
public import PolyEvaluation
import Mathlib.Tactic.Linarith

@[expose] public section

set_option maxHeartbeats 1500000

namespace OdaniUnimodal.Replay

private theorem row_tail_le {n k : ℕ} (hk : k≤n) {a : ℤ}
    (ha : a ∈ (List.range (k+1)).tail.map (fun j => Int.ofNat (chooseFact (n-j) (k-j)))) :
    0 ≤ a ∧ a ≤ (n.choose k:ℤ) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  have hJ : j≤k := Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_mem_tail hj))
  rw [chooseFact_eq]
  refine ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr ?_⟩
  have hkj : k-j≤n-j := Nat.sub_le_sub_right hk j
  have hs : n-j-(k-j)=n-k := by omega
  rw [← Nat.choose_symm hkj,hs,← Nat.choose_symm hk]
  exact Nat.choose_le_choose _ (Nat.sub_le _ _)

private theorem range_succ_cons (k : ℕ) : List.range (k+1) = 0 :: (List.range k).map Nat.succ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ]
    nth_rw 1 [ih]
    rw [show List.range (k+1)=List.range k++[k] from List.range_succ]
    rw [List.map_append]
    rfl

private theorem sum_clipped_nonpos (p : Poly) : (p.map (min 0)).sum≤0 := by
  induction p with
  | nil => decide
  | cons x p ih =>
    exact add_nonpos (min_le_left _ _) ih

private theorem dot_clipped_tail {A : ℤ} (hA : 0≤A) (w p : Poly)
    (hw : ∀ x∈w, 0≤x ∧ x≤A) : A*(p.map (min 0)).sum ≤ dot w p := by
  induction p generalizing w with
  | nil =>
    cases w <;> simp [dot]
  | cons a p ih =>
    cases w with
    | nil =>
      exact mul_nonpos_of_nonneg_of_nonpos hA (sum_clipped_nonpos (a::p))
    | cons b w =>
      have hb := hw b (List.mem_cons_self)
      have h := ih w (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      have H : A*min 0 a ≤ b*a := by
        by_cases hn : 0≤a
        · rw [min_eq_left hn,mul_zero]
          exact mul_nonneg hb.1 hn
        · rw [min_eq_right (le_of_not_ge hn)]
          exact mul_le_mul_of_nonpos_right hb.2 (le_of_not_ge hn)
      simpa only [List.map_cons,List.sum_cons,dot,mul_add] using add_le_add H h

theorem clipped_row_nonneg {want : ℤ} {n : ℕ} {p : Poly}
    (h : clipped want p = true) (w : Poly) (hw : w∈rowsSpec n) : 0≤want*dot w p := by
  unfold clipped at h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
  have hk' : k≤n := Nat.le_of_lt_succ (List.mem_range.mp hk)
  let A : ℤ := n.choose k
  have hA : 0≤A := Int.natCast_nonneg _
  let row := (List.range (k+1)).map fun j => Int.ofNat (chooseFact (n-j) (k-j))
  have hrow : row = A :: row.tail := by
    dsimp only [row,A]
    rw [range_succ_cons]
    simp [List.map_cons,chooseFact_eq]
  have htail : ∀ x∈row.tail, 0≤x ∧ x≤A := fun x hx =>
    row_tail_le hk' (by simpa only [row,range_succ_cons,List.map_cons,List.tail_cons] using hx)
  change 0≤want*dot row p
  rw [← dot_scale_right]
  cases p with
  | nil => cases row <;> simp [dot,scale]
  | cons a p =>
    have H : 0≤want*a+((scale want p).map (min 0)).sum := by
      simpa [scale,List.map_map,Function.comp_def] using of_decide_eq_true h
    have hh := dot_clipped_tail hA row.tail (scale want p) htail
    rw [hrow]
    change 0 ≤ A*(want*a)+dot row.tail (scale want p)
    exact (mul_nonneg hA H).trans (by rw [mul_add]; exact add_le_add le_rfl hh)

theorem fastSigned_sound {n : ℕ} {p : Poly} {want : ℤ}
    (h : fastSigned want (rowsSpec n) p = true) : signed want (rowsSpec n) p = true := by
  simp only [fastSigned,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with h|h
  · rcases h with ⟨hl,hc⟩
    simp only [signed,hl,Bool.true_and,List.all_eq_true,decide_eq_true_eq]
    intro a ha
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact clipped_row_nonneg hc w hw
  · exact h

private theorem signed_pos {p : Poly} {w : List Poly} {want : ℤ}
    (h : signed want w p = true) (x : Poly) (hx : x∈w) : 0≤want*dot x p := by
  simp only [signed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact h.2 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem zipped_dot {p q : Poly} {w : List Poly} {ml mh want : ℤ}
    (hl : ∀ a∈w, 0≤want*(dot a p+ml*dot a q))
    (hh : ∀ a∈w, 0≤want*(dot a p+mh*dot a q)) :
    (List.zipWith (fun c d => decide (0≤want*(c+ml*d) ∧ 0≤want*(c+mh*d)))
      (applyWeights w p) (applyWeights w q)).all id = true := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (fun x hx => hh x (List.mem_cons_of_mem _ hx))
    change decide (0≤want*(dot a p+ml*dot a q) ∧ 0≤want*(dot a p+mh*dot a q)) && _ = true
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true ⟨hl a List.mem_cons_self,hh a List.mem_cons_self⟩,h⟩

theorem fastU_sound {sp : Space} {h beta sigma want ml mh : ℤ} {v : Poly}
    (hp : fastU sp h beta sigma want ml mh v = true) : uCheck sp h beta sigma want ml mh v = true := by
  simp only [fastU,uCheck,Bool.and_eq_true] at hp ⊢
  rcases hp with ⟨⟨⟨hpos,hlen⟩,hlo⟩,hhi⟩
  refine ⟨⟨hpos,hlen⟩,?_⟩
  rw [weights16_eq] at hlo hhi ⊢
  have hpos' (z : ℤ) (hz : fastSigned want (rowsSpec 16)
      (add (uNumerators sp h beta sigma v).1 (scale z (uNumerators sp h beta sigma v).2)) = true)
      (w : Poly) (hw : w∈rowsSpec 16) :
      0≤want*(dot w (uNumerators sp h beta sigma v).1+z*dot w (uNumerators sp h beta sigma v).2) := by
    have hs := signed_pos (fastSigned_sound hz) w hw
    simpa only [dot_add_right,dot_scale_right] using hs
  apply zipped_dot (hpos' ml hlo)
  by_cases hm : ml=mh
  · subst mh
    exact hpos' ml hlo
  · simp only [hm,ite_false] at hhi
    exact hpos' mh hhi

theorem fastPiece_sound {c : Cell} {sig t h : ℤ} {ps : List Poly}
    (hp : fastPiece c sig t h ps = true) : checkPiece c sig t h ps = true := by
  have hr {sp h beta sigma want w l u} (H :
      fastR sp h beta sigma want w (mul l l) (mul u u)=true) :
      rCheck sp h beta sigma want w l u=true := by
    simp only [fastR,rCheck,weights24_eq,Bool.and_eq_true] at H ⊢
    exact ⟨fastSigned_sound H.1,fastSigned_sound H.2⟩
  simp only [fastPiece,checkPiece,Bool.and_eq_true] at hp ⊢
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨hs,hd⟩,h0⟩,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hs,hd⟩,fastU_sound h0⟩,fastU_sound h1⟩,
    fastU_sound h2⟩,fastU_sound h3⟩,hr h4⟩,hr h5⟩,h6⟩

theorem fastStep_sound {c : Cell} {sig : ℤ} {a b : ShootState} {s : Segment}
    (h : fastStep c sig a s = some b) : checkStep c sig a s = some b := by
  rcases a with ⟨t,cs⟩
  simp only [fastStep,checkStep] at h ⊢
  split at h <;> rename_i hstate
  · contradiction
  simp only [hstate,ite_false]
  split at h <;> rename_i hp
  · rw [ite_eq_left (fastPiece_sound hp)]
    exact h
  · contradiction

theorem fastRun_sound {c : Cell} {sig : ℤ} {a b : ShootState} {ss : List Segment}
    (h : fastRun c sig ss a = some b) : runChunk c sig ss a = some b := by
  induction ss generalizing a with
  | nil => exact h
  | cons s ss ih =>
    cases hstep : fastStep c sig a s with
    | none => simp [fastRun,hstep,Option.bind] at h
    | some a' =>
      have hh := fastStep_sound hstep
      rw [fastRun,hstep] at h
      rw [runChunk,hh]
      exact ih h

#print axioms fastRun_sound

end OdaniUnimodal.Replay
