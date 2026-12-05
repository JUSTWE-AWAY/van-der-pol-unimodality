module

public import TensorResidual
public import RootTube

/-! Compositional real theorem for one triangular time piece. The upper
and lower u envelopes are first established, then used to justify the r
residual signs, then the r and u envelopes jointly justify the s tensor. -/

@[expose] public section

open Set

namespace OdaniUnimodal

structure Piece (l r : ℝ) where
  val : ℝ→ℝ
  dv : ℝ→ℝ
  cont : ContinuousOn val (Icc l r)
  deriv : ∀t∈Ioo l r, HasDerivAt val (dv t) t

theorem triangle_ur_piece {l r : ℝ} (u x ul uh rl rh : Piece l r)
    {forceU forceR fmin fmax : ℝ→ℝ}
    (hl : 0≤l) (hr : r≤1)
    (hu : ∀ t∈Ioo l r, 0<u.val t)
    (hul : ∀ t∈Ioo l r, 0<ul.val t) (huh : ∀ t∈Ioo l r, 0<uh.val t)
    (heu : ∀ t∈Ioo l r, OdaniCompact.shootResidual forceU t (u.val t) (u.dv t)=0)
    (heul : ∀ t∈Ioo l r, OdaniCompact.shootResidual forceU t (ul.val t) (ul.dv t)≤0)
    (heuh : ∀ t∈Ioo l r, 0≤OdaniCompact.shootResidual forceU t (uh.val t) (uh.dv t))
    (hex : ∀ t∈Ioo l r, firstResidual t (u.val t) (forceR t) (x.val t) (x.dv t)=0)
    (hforce : ∀ t∈Ioo l r, fmin t≤forceR t ∧ forceR t≤fmax t)
    (hrl₁ : ∀ t∈Ioo l r, firstResidual t (ul.val t) (fmin t) (rl.val t) (rl.dv t)≤0)
    (hrl₂ : ∀ t∈Ioo l r, firstResidual t (uh.val t) (fmin t) (rl.val t) (rl.dv t)≤0)
    (hrh₁ : ∀ t∈Ioo l r, 0≤firstResidual t (ul.val t) (fmax t) (rh.val t) (rh.dv t))
    (hrh₂ : ∀ t∈Ioo l r, 0≤firstResidual t (uh.val t) (fmax t) (rh.val t) (rh.dv t))
    (hstart : ul.val l≤u.val l ∧ u.val l≤uh.val l ∧ rl.val l≤x.val l ∧ x.val l≤rh.val l) :
    ∀ t∈Icc l r, ul.val t≤u.val t ∧ u.val t≤uh.val t ∧ rl.val t≤x.val t ∧ x.val t≤rh.val t := by
  have hlU := OdaniCompact.lower_barrier hl hr u.cont ul.cont u.deriv ul.deriv hu hul heu heul hstart.1
  have hhU := OdaniCompact.upper_barrier hl hr u.cont uh.cont u.deriv uh.deriv hu huh heu heuh hstart.2.1
  have hrealL : ∀ t∈Ioo l r, firstResidual t (u.val t) (forceR t) (rl.val t) (rl.dv t)≤0 := by
    intro t ht
    have htc : t∈Icc l r := ⟨ht.1.le,ht.2.le⟩
    exact first_residual_lower_from_bounds (hul t ht).le (hlU t htc) (hhU t htc)
      (hforce t ht).1 (hrl₁ t ht) (hrl₂ t ht)
  have hrealH : ∀ t∈Ioo l r, 0≤firstResidual t (u.val t) (forceR t) (rh.val t) (rh.dv t) := by
    intro t ht
    have htc : t∈Icc l r := ⟨ht.1.le,ht.2.le⟩
    exact first_residual_upper_from_bounds (hul t ht).le (hlU t htc) (hhU t htc)
      (hforce t ht).2 (hrh₁ t ht) (hrh₂ t ht)
  have hlR := first_lower hl hr x.cont rl.cont x.deriv rl.deriv hu hex hrealL hstart.2.2.1
  have hhR := first_upper hl hr x.cont rh.cont x.deriv rh.deriv hu hex hrealH hstart.2.2.2
  exact fun t ht => ⟨hlU t ht,hhU t ht,hlR t ht,hhR t ht⟩

theorem triangle_s_upper_piece {l r : ℝ} (u x y ul uh rl rh sh : Piece l r)
    (hl : 0≤l) (hr : r≤1) (hu : ∀ t∈Ioo l r, 0<u.val t)
    (hur : ∀ t∈Icc l r, ul.val t≤u.val t ∧ u.val t≤uh.val t ∧ rl.val t≤x.val t ∧ x.val t≤rh.val t)
    (hey : ∀ t∈Ioo l r, secondResidual t (u.val t) (x.val t) (y.val t) (y.dv t)=0)
    (htensor : ∀ t∈Ioo l r, ∀ (k:Fin 4) (j:Fin 3),
      secondRControl t (rl.val t) (rh.val t) j≤secondUControl t (ul.val t) (uh.val t) (sh.val t) (sh.dv t) k)
    (hstart : y.val l≤sh.val l) : ∀ t∈Icc l r, y.val t≤sh.val t := by
  have hres : ∀ t∈Ioo l r, 0≤secondResidual t (u.val t) (x.val t) (sh.val t) (sh.dv t) := by
    intro t ht
    obtain ⟨h1,h2,h3,h4⟩ := hur t ⟨ht.1.le,ht.2.le⟩
    exact second_residual_upper_from_tensor h1 h2 h3 h4 (htensor t ht)
  exact second_upper hl hr y.cont sh.cont y.deriv sh.deriv hu hey hres hstart

theorem triangle_s_lower_piece {l r : ℝ} (u x y ul uh rl rh sl : Piece l r)
    (hl : 0≤l) (hr : r≤1) (hu : ∀ t∈Ioo l r, 0<u.val t)
    (hur : ∀ t∈Icc l r, ul.val t≤u.val t ∧ u.val t≤uh.val t ∧ rl.val t≤x.val t ∧ x.val t≤rh.val t)
    (hey : ∀ t∈Ioo l r, secondResidual t (u.val t) (x.val t) (y.val t) (y.dv t)=0)
    (htensor : ∀ t∈Ioo l r, ∀ (k:Fin 4) (j:Fin 3),
      secondUControl t (ul.val t) (uh.val t) (sl.val t) (sl.dv t) k≤secondRControl t (rl.val t) (rh.val t) j)
    (hstart : sl.val l≤y.val l) : ∀ t∈Icc l r, sl.val t≤y.val t := by
  have hres : ∀ t∈Ioo l r, secondResidual t (u.val t) (x.val t) (sl.val t) (sl.dv t)≤0 := by
    intro t ht
    obtain ⟨h1,h2,h3,h4⟩ := hur t ⟨ht.1.le,ht.2.le⟩
    exact second_residual_lower_from_tensor h1 h2 h3 h4 (htensor t ht)
  exact second_lower hl hr y.cont sl.cont y.deriv sl.deriv hu hey hres hstart

end OdaniUnimodal

#print axioms OdaniUnimodal.triangle_ur_piece
#print axioms OdaniUnimodal.triangle_s_upper_piece
#print axioms OdaniUnimodal.triangle_s_lower_piece
