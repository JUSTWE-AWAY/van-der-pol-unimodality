module

public import CertificateRun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace OdaniUnimodal.Replay

open Set

noncomputable section

private theorem initialU_sound {w c : ℤ} (h : initialU w c = true) :
    0 ≤ (w:ℝ)*(valueTick c-Real.sqrt 2) := by
  have hcheck : 0 < c ∧ 0 ≤ w*(c*c-2*Q^2) := of_decide_eq_true h
  have hQ : 0 < (Q:ℝ) := by norm_num [Q]
  have hc := div_pos (Int.cast_pos.mpr hcheck.1) hQ
  have h0 : 0 ≤ (w:ℝ)*((c:ℝ)*(c:ℝ)-2*(Q:ℝ)^2) := by exact_mod_cast hcheck.2
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have he : (w:ℝ)*((c:ℝ)*(c:ℝ)-2*(Q:ℝ)^2)/(Q:ℝ)^2 =
      (w:ℝ)*(valueTick c-Real.sqrt 2)*(valueTick c+Real.sqrt 2) := by
    unfold valueTick
    field_simp
    nlinarith only [congrArg (fun z : ℝ => (w:ℝ)*(Q:ℝ)^2*z) hs]
  have hh : 0 ≤ (w:ℝ)*((c:ℝ)*(c:ℝ)-2*(Q:ℝ)^2)/(Q:ℝ)^2 :=
    div_nonneg h0 (sq_nonneg _)
  rw [he] at hh
  exact nonneg_of_mul_nonneg_left hh (add_pos_of_pos_of_nonneg hc (Real.sqrt_nonneg _))

private theorem initialR_sound {m : Cell} {w σ c : ℤ} {β : ℝ}
    (hβ : β ∈ Icc (betaTick m.betaLo) (betaTick m.betaHi))
    (h : initialR m σ w c = true) :
    0 ≤ (w:ℝ)*(valueTick c-firstForcing β σ 0/3) := by
  let b := adverse m σ w
  have hI : 0 ≤ w*(3*X*c-σ*2*Q*(b-X)) := of_decide_eq_true h
  have hR : 0 ≤ (w:ℝ)*(3*(X:ℝ)*(c:ℝ)-(σ:ℝ)*2*(Q:ℝ)*((b:ℝ)-(X:ℝ))) := by
    exact_mod_cast hI
  have hx : 0 < (X:ℝ) := by norm_num [X]
  have hq : 0 < (Q:ℝ) := by norm_num [Q]
  have he : (w:ℝ)*(valueTick c-firstForcing (betaTick b) σ 0/3) =
      (w:ℝ)*(3*(X:ℝ)*(c:ℝ)-(σ:ℝ)*2*(Q:ℝ)*((b:ℝ)-(X:ℝ)))/(3*(X:ℝ)*(Q:ℝ)) := by
    unfold valueTick firstForcing betaTick
    norm_num
    field_simp
  have hl : 0 ≤ (w:ℝ)*(valueTick c-firstForcing (betaTick b) σ 0/3) := by
    rw [he]
    exact div_nonneg hR (by positivity)
  have hc := adverse_bound (σ:=σ) (w:=w) hβ
  have hh : (w:ℝ)*(valueTick c-firstForcing β σ 0/3) =
      (w:ℝ)*(valueTick c-firstForcing (betaTick b) σ 0/3) +
      (2/3)*(((w:ℝ)*(σ:ℝ))*(betaTick b-β)) := by
    unfold firstForcing
    norm_num
    ring
  rw [hh]
  exact add_nonneg hl (mul_nonneg (by norm_num) hc)

private def turnSecond (β : ℝ) : ℝ := (2*(β-1)/3)^2/(2*Real.sqrt 2)

private theorem turnSecond_nonneg (β : ℝ) : 0 ≤ turnSecond β := by
  unfold turnSecond
  positivity

private theorem turnSecond_mono {β γ : ℝ} (hβ : 1 ≤ β) (h : β ≤ γ) :
    turnSecond β ≤ turnSecond γ := by
  unfold turnSecond
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sq_le_sq₀ (by linarith) (by linarith)).2
  linarith

private theorem initialS_sq {b c : ℤ} :
    let L := (8*c*c*(3*X)^4 : ℤ)
    let R := (Q^2*(2*(b-X))^4 : ℤ)
    ((L:ℝ) ≤ R ↔ valueTick c ^ 2 ≤ turnSecond (betaTick b)^2) ∧
      ((R:ℝ) ≤ L ↔ turnSecond (betaTick b)^2 ≤ valueTick c^2) := by
  have hQ : 0 < (Q:ℝ) := by norm_num [Q]
  have hX : 0 < (X:ℝ) := by norm_num [X]
  have hK : 0 < 8*(Q:ℝ)^2*(3*(X:ℝ))^4 := by positivity
  have h1 : (valueTick c)^2*(8*(Q:ℝ)^2*(3*(X:ℝ))^4) = ((8*c*c*(3*X)^4:ℤ):ℝ) := by
    simp only [valueTick,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    field_simp
  have h2 : (turnSecond (betaTick b))^2*(8*(Q:ℝ)^2*(3*(X:ℝ))^4) = ((Q^2*(2*(b-X))^4:ℤ):ℝ) := by
    simp only [turnSecond, betaTick, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_ofNat]
    field_simp
    ring
  dsimp only
  rw [← h1, ← h2]
  exact ⟨mul_le_mul_iff_of_pos_right hK, mul_le_mul_iff_of_pos_right hK⟩

private theorem initialS_sound {m : Cell} {σ c : ℤ} {β : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hβ : β ∈ Icc (betaTick m.betaLo) (betaTick m.betaHi))
    (hlo : 1 ≤ betaTick m.betaLo) (h : initialS m σ c = true) :
    0 ≤ -(σ:ℝ)*(valueTick c-turnSecond β) := by
  have hq : 0 ≤ (Q:ℝ) := by norm_num [Q]
  rcases hσ with rfl | rfl
  · have h' : c ≤ 0 ∨ 8*c*c*(3*X)^4 ≤ Q^2*(2*(m.betaLo-X))^4 := by
      exact of_decide_eq_true h
    have hv : valueTick c ≤ turnSecond (betaTick m.betaLo) := by
      rcases h' with hc | hc
      · exact (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc) hq).trans (turnSecond_nonneg _)
      · by_contra! hg
        have hz := (sq_lt_sq₀ (turnSecond_nonneg _) ((turnSecond_nonneg _).trans hg.le)).mpr hg
        have h' := (initialS_sq (b:=m.betaLo) (c:=c)).1.mp (by exact_mod_cast hc)
        exact (not_lt_of_ge h') hz
    have hle : valueTick c ≤ turnSecond β := hv.trans (turnSecond_mono hlo hβ.1)
    simpa only [Int.cast_one,neg_one_mul,neg_nonneg,sub_nonpos] using hle
  · have h' : 0 ≤ c ∧ Q^2*(2*(m.betaHi-X))^4 ≤ 8*c*c*(3*X)^4 := by
      exact of_decide_eq_true h
    have hn : 0 ≤ valueTick c := div_nonneg (by exact_mod_cast h'.1) hq
    have hv : turnSecond (betaTick m.betaHi) ≤ valueTick c :=
      (sq_le_sq₀ (turnSecond_nonneg _) hn).mp
        ((initialS_sq (b:=m.betaHi) (c:=c)).2.mp (by exact_mod_cast h'.2))
    have hle : turnSecond β ≤ valueTick c := (turnSecond_mono (hlo.trans hβ.1) hβ.2).trans hv
    simpa only [Int.cast_neg,Int.cast_one,neg_neg,one_mul,sub_nonneg] using hle

theorem initialCheck_sound {m : Cell} {σ : ℤ} {β μ : ℝ} {xs : List ℤ}
    (S : CellProfiles m σ β μ) (hmeta : validMeta m = true)
    (hβ : β ∈ Icc (betaTick m.betaLo) (betaTick m.betaHi))
    (hc : initialCheck m σ xs = true) : StateBounds S (0,xs) := by
  have hmet : 0 < m.lo ∧ m.lo < m.hi ∧ 3*X < m.betaLo ∧ m.betaLo < m.betaHi ∧ m.mode ≤ 2 :=
    of_decide_eq_true hmeta
  have hb : (3:ℝ) < betaTick m.betaLo := by
    unfold betaTick
    apply (lt_div_iff₀ (by norm_num [X])).mpr
    exact_mod_cast hmet.2.2.1
  simp only [initialCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hc
  rcases hc with ⟨_,hσ,hUL,hUH,hML,hMH,hRL,hRH,hs⟩
  have huL := initialU_sound hUL
  have huH := initialU_sound hUH
  have hmL := initialU_sound hML
  have hmH := initialU_sound hMH
  have hrL := initialR_sound hβ hRL
  have hrH := initialR_sound hβ hRH
  change CellBounds S (timeTick 0) (fun i => valueTick (coeff xs i))
  rw [timeTick_zero]
  constructor
  · rw [S.main.initial]
    simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,neg_nonneg,sub_nonpos] using huL
  · rw [S.main.initial]
    simpa only [Int.cast_one,one_mul,sub_nonneg] using huH
  · rwa [S.lowerMidpoint.initial]
  · rw [S.upperMidpoint.initial]
    simpa only [Int.cast_neg] using hmH
  · rw [S.main.firstInitial]
    simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,neg_nonneg,sub_nonpos] using hrL
  · rw [S.main.firstInitial]
    simpa only [Int.cast_one,one_mul,sub_nonneg] using hrH
  · intro hm
    rw [ite_eq_left hm] at hs
    have hSecond : S.main.s.val 0 = turnSecond β := by
      rw [S.main.secondInitial,S.main.firstInitial]
      rcases hσ with he | he
      · simp [firstForcing,turnSecond,he]
      · simp [firstForcing,turnSecond,he]
        ring
    rw [hSecond]
    exact initialS_sound hσ hβ (by linarith) hs

#print axioms initialCheck_sound

end

end OdaniUnimodal.Replay
