module

public import CertificateBarriers

@[expose] public section

namespace OdaniUnimodal.Replay

open Set

private theorem zipped_head (a : List ℤ) (b : List Poly) (h : a.length=b.length) (i : ℕ) :
    (curve (List.zipWith List.cons a b) i).headD 0 = coeff a i := by
  induction a generalizing b i with
  | nil =>
    have hb : b=[] := List.length_eq_zero_iff.mp (by simpa using h.symm)
    subst b
    rfl
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs =>
      cases i with
      | zero => rfl
      | succ i => exact ih bs (by simpa using h) i

private theorem poly_sum_coeff (p : List Poly) (i : ℕ) :
    (curve p i).sum = coeff (p.map List.sum) i := by
  simp only [curve, coeff, List.getElem?_map]
  cases p[i]? <;> rfl

def StateBounds {m : Cell} {σ : ℤ} {β μ : ℝ} (S : CellProfiles m σ β μ)
    (st : ShootState) : Prop :=
  CellBounds S (timeTick st.1) (fun i => valueTick (coeff st.2 i))

theorem checkStep_sound {m : Cell} {σ : ℤ} {β μ : ℝ} {st₀ st₁ : ShootState} {seg : Segment}
    (S : CellProfiles m σ β μ) (hmeta : validMeta m = true)
    (hβ : β ∈ Icc (betaTick m.betaLo) (betaTick m.betaHi))
    (hμ : μ ∈ Icc (muTick m.lo) (muTick m.hi))
    (hc : checkStep m σ st₀ seg = some st₁) (hstart : StateBounds S st₀) :
    StateBounds S st₁ := by
  obtain ⟨t, prior⟩ := st₀
  let h := seg.width
  let ps := List.zipWith List.cons prior seg.tails
  change (if ¬(0≤t ∧ 0<h ∧ t+h≤T ∧ prior.length=curveCount m ∧
    seg.tails.length=curveCount m) then none else
    if checkPiece m σ t h ps then some (t+h,ps.map List.sum) else none) = some st₁ at hc
  split at hc
  · contradiction
  · rename_i hnot
    have hall := not_not.mp hnot
    obtain ⟨ht,hh,he,hlen,htails⟩ := hall
    split at hc
    · rename_i hc'
      injection hc with hstate
      subst st₁
      have hleft : (fun i => (certificatePiece (curve ps i) t h).val (timeTick t)) =
          (fun i => valueTick (coeff prior i)) := by
        funext i
        rw [certificatePiece_left, zipped_head prior seg.tails (hlen.trans htails.symm)]
      have hright : (fun i => (certificatePiece (curve ps i) t h).val (timeTick (t+h))) =
          (fun i => valueTick (coeff (ps.map List.sum) i)) := by
        funext i
        rw [certificatePiece_right _ hh.ne', poly_sum_coeff]
      have hstart' : CellBounds S (timeTick t)
          (fun i => (certificatePiece (curve ps i) t h).val (timeTick t)) := hleft.symm ▸ hstart
      have hb := certificatePiece_sound S hmeta hβ hμ ht hh he hc' hstart'
        (timeTick (t+h)) ⟨timeTick_mono (by omega), le_rfl⟩
      unfold StateBounds
      rw [← hright]
      exact hb
    · contradiction

/-- Replay of any accepted sequence of time pieces preserves the enclosure
at each seam. The output is an enclosure of the actual shoot variations. -/
theorem runChunk_sound {m : Cell} {σ : ℤ} {β μ : ℝ} {st₀ st₁ : ShootState} {segs : List Segment}
    (S : CellProfiles m σ β μ) (hmeta : validMeta m = true)
    (hβ : β ∈ Icc (betaTick m.betaLo) (betaTick m.betaHi))
    (hμ : μ ∈ Icc (muTick m.lo) (muTick m.hi))
    (hc : runChunk m σ segs st₀ = some st₁) (hstart : StateBounds S st₀) :
    StateBounds S st₁ := by
  induction segs generalizing st₀ with
  | nil =>
    have he : st₀=st₁ := Option.some.inj hc
    exact he ▸ hstart
  | cons seg rest ih =>
    change (checkStep m σ st₀ seg).bind (runChunk m σ rest) = some st₁ at hc
    cases h : checkStep m σ st₀ seg with
    | none => rw [h] at hc; contradiction
    | some middle =>
      rw [h, Option.bind_some] at hc
      exact ih hc (checkStep_sound S hmeta hβ hμ h hstart)

#print axioms checkStep_sound
#print axioms runChunk_sound

end OdaniUnimodal.Replay
