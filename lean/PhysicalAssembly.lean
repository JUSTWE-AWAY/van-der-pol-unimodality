import NormalizedOrbit
import ShootingImplicit
import StrongTail
import WeakMonotonicity

set_option Elab.async false

namespace VdPUnimodality

open Filter Set
open scoped Topology

private theorem parameter_partial {G : ℝ × ℝ → ℝ} {m a p d : ℝ}
    (h : HasFDerivAt G (partials p d) (m, a)) :
    HasDerivAt (fun μ => G (μ, a)) p m := by
  have hl := (hasDerivAt_id m).prodMk (hasDerivAt_const m a)
  simpa only [Function.comp_def, id_eq, partials_apply, mul_one, mul_zero, add_zero]
    using h.comp_hasDerivAt m hl

private theorem amplitude_partial {G : ℝ × ℝ → ℝ} {m a p d : ℝ}
    (h : HasFDerivAt G (partials p d) (m, a)) :
    HasDerivAt (fun b => G (m, b)) d a := by
  have hl := (hasDerivAt_const a m).prodMk (hasDerivAt_id a)
  simpa only [Function.comp_def, id_eq, partials_apply, mul_one, mul_zero, zero_add]
    using h.comp_hasDerivAt a hl

/-- Data connecting the spatial sensitivity system to the normalized mismatch.
The endpoint formula may be local in the damping parameter. -/
structure StrongIdentification (G : ℝ × ℝ → ℝ) (m a : ℝ) where
  alpha : ℝ
  alpha_pos : 0 < alpha
  scale_eq : alpha^3*m^2 = 1
  a_lo : 2 ≤ a
  a_hi : a < 81/40
  plus : VdpStrong.ShootingBranch (alpha^3) a 1
  minus : VdpStrong.ShootingBranch (alpha^3) a (-1)
  mismatch : ℝ → ℝ
  epsDeriv : HasDerivAt mismatch (plus.z a-minus.z a) ((m^2)⁻¹)
  parameterEquality :
    (fun μ => G (μ, a)) =ᶠ[𝓝 m] (fun μ => μ/a*mismatch ((μ^2)⁻¹))

theorem StrongIdentification.partial_pos {G : ℝ × ℝ → ℝ} {m a p d : ℝ}
    (S : StrongIdentification G m a) (hm : 20 ≤ m)
    (hroot : G (m,a) = 0) (hG : HasFDerivAt G (partials p d) (m,a)) : 0 < p := by
  have ha : 0 < a := by linarith [S.a_lo]
  have hμ : 0 < m := by linarith
  have hzero := S.parameterEquality.eq_of_nhds
  change G (m, a) = m/a*S.mismatch ((m^2)⁻¹) at hzero
  rw [hroot] at hzero
  have hzero' := (mul_eq_zero.mp hzero.symm).resolve_left (div_pos hμ ha).ne'
  have hs := VdpStrong.strongTail_normalized_mismatch_pos
    S.alpha_pos hm S.scale_eq S.a_lo S.a_hi S.plus S.minus hzero' S.epsDeriv
  have hpd := (parameter_partial hG).congr_of_eventuallyEq S.parameterEquality.symm
  rwa [hpd.deriv] at hs

/-- Assembly for the physical limit-cycle amplitude. The normalized shoot
families, their regularity, and the stated weak and compact real inequalities
remain explicit inputs. The conclusion describes periodic solutions of the
original first-order van der Pol system. -/
theorem physicalAmplitude_strictUnimodality_of_certified_shoots
    {G P D J C : ℝ × ℝ → ℝ}
    (hG : ∀ m > 0, ∀ a > Real.sqrt 3,
      HasStrictFDerivAt G (partials (P (m,a)) (D (m,a))) (m,a))
    (hD : ∀ m > 0, ∀ a > Real.sqrt 3, 0 < D (m,a))
    (hP : ∀ m > 0, ∀ a > Real.sqrt 3, HasFDerivAt P (partials (J (m,a)) (C (m,a))) (m,a))
    (hbracket : ∀ m > 0, ∃ l r, Real.sqrt 3 < l ∧ l < r ∧ G (m,l) < 0 ∧ 0 < G (m,r))
    (hshoot : ∀ m > 0, ∀ a > Real.sqrt 3,
      ∃ (minus : NormalizedShoot m a) (plus : NormalizedShoot (-m) a),
        G (m,a) = plus.u 1-minus.u 1)
    (hweak : ∀ m ∈ Ioc (0 : ℝ) (1/4), ∀ a > Real.sqrt 3, G (m,a)=0 → P (m,a)<0)
    (hinc : ∀ m ∈ Icc (1/4 : ℝ) (16/5), ∀ a > Real.sqrt 3, G (m,a)=0 → P (m,a)<0)
    (htrans : ∀ m ∈ Icc (16/5 : ℝ) (17/5), ∀ a > Real.sqrt 3,
      G (m,a)=0 → P (m,a)=0 → 0 < J (m,a))
    (hdec : ∀ m ∈ Icc (17/5 : ℝ) 20, ∀ a > Real.sqrt 3, G (m,a)=0 → 0 < P (m,a))
    (hstrong : ∀ m ≥ 20, ∀ a > Real.sqrt 3, G (m,a)=0 → Nonempty (StrongIdentification G m a)) :
    ∃ A : ℝ → ℝ,
      (∀ m > 0, IsVdpAmplitude m (A m)) ∧
      ∃ peak ∈ Ioo (16/5 : ℝ) (17/5), deriv A peak=0 ∧
        StrictMonoOn A (Ioc 0 peak) ∧ StrictAntiOn A (Ici peak) ∧
        IsPositivePeak A peak ∧ (∀ ν, IsPositivePeak A ν → ν=peak) := by
  classical
  have roots (m : ℝ) (hm : 0 < m) :
      ∃ a > Real.sqrt 3, G (m,a)=0 ∧ ∀ b > Real.sqrt 3, G (m,b)=0 → b=a := by
    obtain ⟨l,r,hl,hlr,hleft,hright⟩ := hbracket m hm
    obtain ⟨a,ha,ha0,huni⟩ := shootingRoot_unique hl hlr
      (fun b hb => amplitude_partial (hG m hm b hb).hasFDerivAt)
      (hD m hm) hleft hright
    exact ⟨a,hl.trans ha.1,ha0,huni⟩
  let A : ℝ → ℝ := fun m => if hm : 0 < m then (roots m hm).choose else 0
  have prop (m : ℝ) (hm : 0 < m) :=
    show Real.sqrt 3 < A m ∧ G (m,A m)=0 ∧
      (∀ b > Real.sqrt 3, G (m,b)=0 → b=A m) by
      simpa only [A, dite_eq_left hm] using (roots m hm).choose_spec
  refine ⟨A, ?_, ?_⟩
  · intro m hm
    obtain ⟨minus,plus,he⟩ := hshoot m hm (A m) (prop m hm).1
    rw [(prop m hm).2.1] at he
    exact normalized_match_yields_amplitude
      ((Real.sqrt_nonneg 3).trans_lt (prop m hm).1) minus plus
      (sub_eq_zero.mp he.symm)
  apply shootingAmplitude_strictUnimodality (l := 16/5) (r := 17/5)
    (by norm_num) (by norm_num) (fun m hm => (prop m hm).1)
    (fun m hm => (prop m hm).2.1) (fun m hm => (prop m hm).2.2)
    (fun m hm => hG m hm (A m) (prop m hm).1)
    (fun m hm => hD m hm (A m) (prop m hm).1)
    (fun m hm => hP m hm (A m) (prop m hm).1)
  · intro m hm
    rcases le_total m (1/4) with hs | hs
    · exact hweak m ⟨hm.1,hs⟩ (A m) (prop m hm.1).1 (prop m hm.1).2.1
    · exact hinc m ⟨hs,hm.2⟩ (A m) (prop m hm.1).1 (prop m hm.1).2.1
  · intro m hm
    have hm0 : 0 < m := (by norm_num : (0:ℝ) < 17/5).trans_le hm
    rcases le_total m 20 with hs | hs
    · exact hdec m ⟨hm,hs⟩ (A m) (prop m hm0).1 (prop m hm0).2.1
    · obtain ⟨S⟩ := hstrong m hs (A m) (prop m hm0).1 (prop m hm0).2.1
      exact S.partial_pos hs (prop m hm0).2.1 (hG m hm0 (A m) (prop m hm0).1).hasFDerivAt
  · intro m hm hz
    have hm0 : 0 < m := (by norm_num : (0:ℝ) < 16/5).trans_le hm.1
    exact htrans m hm (A m) (prop m hm0).1 (prop m hm0).2.1 hz

#print axioms StrongIdentification.partial_pos
#print axioms physicalAmplitude_strictUnimodality_of_certified_shoots

end VdPUnimodality
