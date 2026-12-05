module

public import PackedCompactCore
public import FastCompactSound
import PackedCompactAlgebra

@[expose] public section

set_option maxHeartbeats 1500000

namespace OdaniUnimodal.Replay

private theorem packed_u_sound (sp : Space) (h beta sig : ℤ) (p : Poly) :
    (packedUNumerators sp h beta sig p).1.Sound (uNumerators sp h beta sig p).1 ∧
      (packedUNumerators sp h beta sig p).2.Sound (uNumerators sp h beta sig p).2 := by
  let v := PackedPoly.input_sound p
  let z := PackedPoly.input_sound sp.z
  let c := PackedPoly.input_sound sp.c
  let b := PackedPoly.input_sound (bpoly sp beta)
  let d1 := z.mul (v.mul (PackedPoly.input_sound (derivative p)))
  let d2 := (v.mul v).scale h
  let d3 := c.scale (-2*h*X*T^3*M*Q^2)
  exact ⟨((d1.add d2).scale (X*T^5*M)).add d3,(b.mul (z.mul v)).scale (-sig*2*h*Q)⟩

private theorem packed_r_sound (sp : Space) (h beta sig : ℤ) (p v : Poly) :
    (packedRNumerator sp h beta sig p v).Sound (rNumerator sp h beta sig p (mul v v)) := by
  let u := PackedPoly.input_sound v
  let v2 := u.mul u
  let b := PackedPoly.input_sound (bpoly sp beta)
  let c := PackedPoly.input_sound sp.c
  let d := PackedPoly.input_sound (weightedDerivative sp h 2 p)
  let w := PackedPoly.input_sound p
  exact (((v2.mul d).scale (X*T^4)).add ((v2.mul b).scale (-sig*2*h*Q))).add
    ((c.mul w).scale (2*h*X*T^2*Q^2))

private theorem packedU_sound {sp : Space} {h beta sig want ml mh : ℤ} {v : Poly}
    (H : packedU sp h beta sig want ml mh v=true) :
    uCheck sp h beta sig want ml mh v=true := by
  simp only [packedU,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at H
  rcases H with H|H
  · rcases H with ⟨⟨⟨hpos,hLen⟩,hlo⟩,hhi⟩
    simp only [uCheck,Bool.and_eq_true,decide_eq_true_eq]
    obtain ⟨ha,hb⟩ := packed_u_sound sp h beta sig v
    refine ⟨⟨hpos,ha.len.trans hLen.1,hb.len.trans hLen.2⟩,?_⟩
    rw [weights16_eq]
    let a := packedUNumerators sp h beta sig v
    have hg (m : ℤ) (hm : packedClip want (a.1.add (a.2.scale m))=true)
        (w : Poly) (hw : w∈rowsSpec 16) :
        0≤want*(dot w (uNumerators sp h beta sig v).1+m*dot w (uNumerators sp h beta sig v).2) := by
      have hh := clipped_row_nonneg (packedClip_sound (ha.add (hb.scale m)) hm) w hw
      simpa only [dot_add_right,dot_scale_right] using hh
    apply zipped_dot (hg ml hlo)
    by_cases he : ml=mh
    · subst mh
      exact hg ml hlo
    · exact hg mh (by simpa only [he,ite_false] using hhi)
  · exact fastU_sound H

private theorem packedR_sound {sp : Space} {h beta sig want : ℤ} {w ul uh : Poly}
    (H : packedR sp h beta sig want w ul uh=true) :
    rCheck sp h beta sig want w ul uh=true := by
  simp only [packedR,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at H
  have hs {P : PackedPoly} {p : Poly} (hP : P.Sound p) (hL : P.size≤25) (hC : packedClip want P=true) :
      signed want (rowsSpec 24) p=true := by
    apply fastSigned_sound
    have hlen : p.length≤(rowsSpec 24).length := hP.len.trans hL
    simp [fastSigned,hlen,packedClip_sound hP hC]
  simp only [rCheck,weights24_eq,Bool.and_eq_true]
  rcases H with ⟨⟨hlen,hlo⟩,hhi⟩|H
  · exact ⟨hs (packed_r_sound sp h beta sig w ul) hlen.1 hlo,
      hs (packed_r_sound sp h beta sig w uh) hlen.2 hhi⟩
  · simp only [fastR,weights24_eq,Bool.and_eq_true] at H
    exact ⟨fastSigned_sound H.1,fastSigned_sound H.2⟩

private theorem packedPiece_sound {c : Cell} {sig t h : ℤ} {ps : List Poly}
    (H : packedPiece c sig t h ps=true) : checkPiece c sig t h ps=true := by
  simp only [packedPiece,checkPiece,Bool.and_eq_true] at H ⊢
  rcases H with ⟨⟨⟨⟨⟨⟨⟨⟨hshape,hlen⟩,h0⟩,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hshape,hlen⟩,packedU_sound h0⟩,packedU_sound h1⟩,packedU_sound h2⟩,
    packedU_sound h3⟩,packedR_sound h4⟩,packedR_sound h5⟩,h6⟩

private theorem packedStep_sound {c : Cell} {sig : ℤ} {a b : ShootState} {s : Segment}
    (h : packedStep c sig a s=some b) : checkStep c sig a s=some b := by
  rcases a with ⟨t,cs⟩
  simp only [packedStep,checkStep] at h ⊢
  split at h <;> rename_i hstate
  · contradiction
  simp only [hstate,ite_false]
  split at h <;> rename_i hp
  · rw [ite_eq_left (packedPiece_sound hp)]
    exact h
  · contradiction

theorem packedRun_sound {c : Cell} {sig : ℤ} {a b : ShootState} {ss : List Segment}
    (h : packedRun c sig ss a=some b) : runChunk c sig ss a=some b := by
  induction ss generalizing a with
  | nil => exact h
  | cons s ss ih =>
    cases hstep : packedStep c sig a s with
    | none => simp [packedRun,hstep,Option.bind] at h
    | some a' =>
      rw [packedRun,hstep] at h
      rw [runChunk,packedStep_sound hstep]
      exact ih h

#print axioms packedRun_sound

end OdaniUnimodal.Replay
