module

public import TriangleBarriers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Exact real algebra for the tensor control coefficients of the second
variation residual. Uses de Casteljau repeated convex interpolation; no
positivity of the first or second variation is needed. -/

@[expose] public section

namespace OdaniUnimodal

noncomputable def mix (x a b : ℝ) : ℝ := (1-x)*a+x*b

theorem mix_mono {x a b c d : ℝ} (hx : 0≤x) (hx1 : x≤1)
    (ha : a≤c) (hb : b≤d) : mix x a b≤mix x c d := by
  exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hx1))
    (mul_le_mul_of_nonneg_left hb hx)

theorem mix_same (x a : ℝ) : mix x a a=a := by unfold mix; ring

theorem le_mix {x a b c : ℝ} (hx : 0≤x) (hx1 : x≤1) (ha : c≤a) (hb : c≤b) :
    c≤mix x a b := by
  simpa only [mix_same] using mix_mono hx hx1 ha hb

theorem mix_le {x a b c : ℝ} (hx : 0≤x) (hx1 : x≤1) (ha : a≤c) (hb : b≤c) :
    mix x a b≤c := by
  simpa only [mix_same] using mix_mono hx hx1 ha hb

noncomputable def blend2 (x : ℝ) (A : Fin 3 → ℝ) : ℝ :=
  mix x (mix x (A 0) (A 1)) (mix x (A 1) (A 2))

noncomputable def blend3 (x : ℝ) (A : Fin 4 → ℝ) : ℝ :=
  mix x (mix x (mix x (A 0) (A 1)) (mix x (A 1) (A 2)))
    (mix x (mix x (A 1) (A 2)) (mix x (A 2) (A 3)))

theorem le_blend2 {x c : ℝ} {A : Fin 3→ℝ} (hx : 0≤x) (hx1 : x≤1)
    (hA : ∀ i, c≤A i) : c≤blend2 x A := by
  exact le_mix hx hx1 (le_mix hx hx1 (hA 0) (hA 1)) (le_mix hx hx1 (hA 1) (hA 2))

theorem blend2_le {x c : ℝ} {A : Fin 3→ℝ} (hx : 0≤x) (hx1 : x≤1)
    (hA : ∀ i, A i≤c) : blend2 x A≤c := by
  exact mix_le hx hx1 (mix_le hx hx1 (hA 0) (hA 1)) (mix_le hx hx1 (hA 1) (hA 2))

theorem le_blend3 {x c : ℝ} {A : Fin 4→ℝ} (hx : 0≤x) (hx1 : x≤1)
    (hA : ∀ i, c≤A i) : c≤blend3 x A := by
  exact le_mix hx hx1
    (le_mix hx hx1 (le_mix hx hx1 (hA 0) (hA 1)) (le_mix hx hx1 (hA 1) (hA 2)))
    (le_mix hx hx1 (le_mix hx hx1 (hA 1) (hA 2)) (le_mix hx hx1 (hA 2) (hA 3)))

theorem blend3_le {x c : ℝ} {A : Fin 4→ℝ} (hx : 0≤x) (hx1 : x≤1)
    (hA : ∀ i, A i≤c) : blend3 x A≤c := by
  exact mix_le hx hx1
    (mix_le hx hx1 (mix_le hx hx1 (hA 0) (hA 1)) (mix_le hx hx1 (hA 1) (hA 2)))
    (mix_le hx hx1 (mix_le hx hx1 (hA 1) (hA 2)) (mix_le hx hx1 (hA 2) (hA 3)))

noncomputable def secondUControl (t ul uh s ds : ℝ) (k : Fin 4) : ℝ :=
  ul^(3-k.val)*uh^k.val*(t*ds+3*s) +
    2*(1-t^2)*s*((3-(k.val:ℝ))*ul+(k.val:ℝ)*uh)/3

noncomputable def secondRControl (t rl rh : ℝ) (j : Fin 3) : ℝ :=
  4*(1-t^2)*rl^(2-j.val)*rh^j.val

/-- Algebraic tensor identity connecting the twelve checked control values
to the second derivative residual at a pair of convex interpolants. -/
theorem second_residual_blend_identity (t theta eta ul uh rl rh s ds : ℝ) :
    secondResidual t (mix theta ul uh) (mix eta rl rh) s ds =
      blend3 theta (secondUControl t ul uh s ds) -
        blend2 eta (secondRControl t rl rh) := by
  unfold secondResidual blend3 blend2 mix secondUControl secondRControl
  norm_num
  ring

theorem exists_mix_of_between {l x r : ℝ} (hl : l≤x) (hr : x≤r) :
    ∃ theta : ℝ, 0≤theta ∧ theta≤1 ∧ mix theta l r=x := by
  by_cases heq : l=r
  · subst r
    have hx : x=l := le_antisymm hr hl
    subst x
    exact ⟨0,le_rfl,by norm_num,mix_same _ _⟩
  · have hlt : l<r := lt_of_le_of_ne (hl.trans hr) heq
    let theta : ℝ := (x-l)/(r-l)
    refine ⟨theta,div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hlt.le),?_ ,?_⟩
    · exact (div_le_iff₀ (sub_pos.mpr hlt)).2 (by linarith)
    · unfold mix theta
      field_simp [sub_ne_zero.mpr (ne_of_gt hlt)]
      ring

/-- All twelve pairwise nonnegative control differences imply the true
second-variation upper residual for every u,r within the envelopes. -/
theorem second_residual_upper_from_tensor {t ul u uh rl p rh s ds : ℝ}
    (hul : ul≤u) (huh : u≤uh) (hrl : rl≤p) (hrh : p≤rh)
    (h : ∀ (k : Fin 4) (j : Fin 3),
      secondRControl t rl rh j≤secondUControl t ul uh s ds k) :
    0≤secondResidual t u p s ds := by
  obtain ⟨theta,ht,ht1,hut⟩ := exists_mix_of_between hul huh
  obtain ⟨eta,he,he1,hpt⟩ := exists_mix_of_between hrl hrh
  rw [← hut,← hpt,second_residual_blend_identity]
  apply sub_nonneg.mpr
  exact blend2_le he he1 (fun j => le_blend3 ht ht1 (fun k => h k j))

theorem second_residual_lower_from_tensor {t ul u uh rl p rh s ds : ℝ}
    (hul : ul≤u) (huh : u≤uh) (hrl : rl≤p) (hrh : p≤rh)
    (h : ∀ (k : Fin 4) (j : Fin 3),
      secondUControl t ul uh s ds k≤secondRControl t rl rh j) :
    secondResidual t u p s ds≤0 := by
  obtain ⟨theta,ht,ht1,hut⟩ := exists_mix_of_between hul huh
  obtain ⟨eta,he,he1,hpt⟩ := exists_mix_of_between hrl hrh
  rw [← hut,← hpt,second_residual_blend_identity]
  apply sub_nonpos.mpr
  exact blend3_le ht ht1 (fun k => le_blend2 he he1 (fun j => h k j))

end OdaniUnimodal

#print axioms OdaniUnimodal.second_residual_blend_identity
#print axioms OdaniUnimodal.exists_mix_of_between
#print axioms OdaniUnimodal.second_residual_upper_from_tensor
#print axioms OdaniUnimodal.second_residual_lower_from_tensor
