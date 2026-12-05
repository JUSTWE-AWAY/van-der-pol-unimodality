import WeakCandidatePolynomials

set_option Elab.async false

namespace VdPUnimodality

open Set UnimodalityWeak

noncomputable section

theorem weakNode_monotone : Monotone weakNode := by
  intro j k hjk
  exact div_le_div_of_nonneg_right (by exact_mod_cast hjk) (by norm_num)

theorem weakNode_zero : weakNode 0=0 := by norm_num [weakNode]
theorem weakNode_end : weakNode 8=1 := by norm_num [weakNode]

private theorem weakNode_cover (n : ℕ) {t : ℝ}
    (ht : t∈Icc 0 (weakNode (n+1))) :
    ∃ j≤n, t∈Icc (weakNode j) (weakNode (j+1)) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by rwa [weakNode_zero]⟩
  | succ n ih =>
    rcases le_or_gt t (weakNode (n+1)) with h|h
    · obtain ⟨j,hj,hjt⟩ := ih ⟨ht.1,h⟩
      exact ⟨j,hj.trans (Nat.le_succ n),hjt⟩
    · exact ⟨n+1,le_rfl,h.le,ht.2⟩

def weakPartition : TimePartition where
  count := 8
  node := weakNode
  starts := weakNode_zero
  bounded j hj := ⟨weakNode_zero ▸ weakNode_monotone (Nat.zero_le j),
    weakNode_end ▸ weakNode_monotone hj⟩
  ordered j _ := weakNode_monotone (Nat.le_succ j)
  cover t ht := by
    obtain ⟨j,hj,htj⟩ := weakNode_cover 7 (by simpa only [weakNode_end] using ht : t∈Icc 0 (weakNode 8))
    exact ⟨j,by omega,htj⟩

/-- Assemble the first n+1 pieces with the left value at each seam. -/
def weakJoin (f : ℕ→ℝ→ℝ) : ℕ→ℝ→ℝ
  | 0 => f 0
  | n+1 => fun t => if t≤weakNode (n+1) then weakJoin f n t else f (n+1) t

theorem weakJoin_open (f : ℕ→ℝ→ℝ) {n j : ℕ} (hj : j≤n) {t : ℝ}
    (ht : t∈Ioo (weakNode j) (weakNode (j+1))) : weakJoin f n t=f j t := by
  induction n with
  | zero =>
    have hj' : j=0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases he : j=n+1
    · subst j
      simp [weakJoin,ht.1.not_ge]
    · have h' : j≤n := by omega
      have hle := ht.2.le.trans (weakNode_monotone (Nat.succ_le_succ h'))
      simpa only [weakJoin,ite_eq_left hle] using ih h'

theorem weakJoin_closed (f : ℕ→ℝ→ℝ) {n : ℕ}
    (hseam : ∀ k<n, f k (weakNode (k+1))=f (k+1) (weakNode (k+1)))
    {j : ℕ} (hj : j≤n) : EqOn (weakJoin f n) (f j) (Icc (weakNode j) (weakNode (j+1))) := by
  induction n generalizing j with
  | zero =>
    have hj' : j=0 := by omega
    subst j
    exact eqOn_refl _ _
  | succ n ih =>
    have hseam' k (hk : k<n) := hseam k (hk.trans (Nat.lt_succ_self n))
    intro t ht
    by_cases he : j=n+1
    · subst j
      rcases eq_or_lt_of_le ht.1 with hh|hh
      · subst t
        simp only [weakJoin,ite_eq_left le_rfl]
        rw [ih hseam' le_rfl ⟨weakNode_monotone (Nat.le_succ n),le_rfl⟩]
        exact hseam n (Nat.lt_succ_self n)
      · simp only [weakJoin,ite_eq_right hh.not_ge]
    · have h' : j≤n := by omega
      have hle := ht.2.trans (weakNode_monotone (Nat.succ_le_succ h'))
      simpa only [weakJoin,ite_eq_left hle] using ih hseam' h' ht

theorem weakJoin_continuous (f : ℕ→ℝ→ℝ) {n : ℕ}
    (hseam : ∀ k<n, f k (weakNode (k+1))=f (k+1) (weakNode (k+1)))
    (hc : ∀ j≤n, ContinuousOn (f j) (Icc (weakNode j) (weakNode (j+1)))) :
    ContinuousOn (weakJoin f n) (Icc 0 (weakNode (n+1))) := by
  induction n with
  | zero =>
    rw [← weakNode_zero]
    exact hc 0 le_rfl
  | succ n ih =>
    have hn := weakNode_monotone (Nat.zero_le (n+1))
    rw [weakNode_zero] at hn
    rw [← Icc_union_Icc_eq_Icc hn (weakNode_monotone (Nat.le_succ (n+1)))]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · have h := ih (fun k hk => hseam k (hk.trans (Nat.lt_succ_self n)))
        (fun j hj => hc j (hj.trans (Nat.le_succ n)))
      apply h.congr
      intro t ht
      simp only [weakJoin,ite_eq_left ht.2]
    · exact (hc (n+1) le_rfl).congr (weakJoin_closed f hseam le_rfl)

theorem weakJoin_endpoint (f : ℕ→ℝ→ℝ)
    (hseam : ∀ k<7, f k (weakNode (k+1))=f (k+1) (weakNode (k+1))) :
    weakJoin f 7 1=f 7 1 := by
  rw [← weakNode_end]
  exact weakJoin_closed f hseam le_rfl ⟨weakNode_monotone (by decide),le_rfl⟩

#print axioms weakJoin_closed
#print axioms weakJoin_continuous

end

end VdPUnimodality
