import WeakFamily
import SensitivityDrift

set_option Elab.async false

namespace VdPUnimodality

open Set OdaniUnimodal.Replay
open scoped ContDiff

noncomputable section

namespace SmoothNormalizedFamily

def weakU (N : SmoothNormalizedFamily) (a : ℝ) : Coordinates → ℝ := N.dampingSlice a 1
def weakP (N : SmoothNormalizedFamily) (a : ℝ) : Coordinates → ℝ := dparameter (N.weakU a)
def weakZ (N : SmoothNormalizedFamily) (a : ℝ) : Coordinates → ℝ := dparameter (N.weakP a)
def weakW (N : SmoothNormalizedFamily) (a : ℝ) : Coordinates → ℝ := dparameter (N.weakZ a)

theorem weak_solution_eqs (N : SmoothNormalizedFamily) {a t m : ℝ}
    (ha : Real.sqrt 3 < a) (ht : t ∈ Ioo (0:ℝ) 1) :
    let u := N.weakU a (t,m)
    let p := N.weakP a (t,m)
    let z := N.weakZ a (t,m)
    let w := N.weakW a (t,m)
    HasDerivAt (fun s => N.weakU a (s,m)) (shootDrift t u + m*firstForcing (a^2) 1 t) t ∧
      HasDerivAt (fun s => N.weakP a (s,m)) (drift_u t u*p + firstForcing (a^2) 1 t) t ∧
      HasDerivAt (fun s => N.weakZ a (s,m)) (drift_u t u*z + drift_uu t u*p^2) t ∧
      HasDerivAt (fun s => N.weakW a (s,m))
        (drift_u t u*w + 3*drift_uu t u*p*z + drift_uuu t u*p^3) t := by
  have h₀ : ContDiffAt ℝ 4 (N.weakU a) (t,m) :=
    (N.dampingSlice_smooth (σ:=1) ha (Ioo_subset_Icc_self ht)).of_le (by simp)
  have h₁ := dparameter_contDiffAt (n:=3) h₀
  have h₂ := dparameter_contDiffAt (n:=2) h₁
  have h₃ := dparameter_contDiffAt (n:=1) h₂
  have h : SmoothShoot (N.weakU a) (Ioo (0:ℝ) 1 ×ˢ (univ : Set ℝ)) (firstForcing (a^2) 1) := {
    isOpen_region := isOpen_Ioo.prod isOpen_univ
    smooth q hq := ((N.dampingSlice_smooth (σ:=1) ha (Ioo_subset_Icc_self hq.1)).of_le
      (by simp : (4:ℕ∞ω) ≤ ω)).contDiffWithinAt
    time_ne q hq := (show q.1 ∈ Ioo (0:ℝ) 1 from hq.1).1.ne'
    speed_ne q hq := (N.positive (-1*q.2) a ha q.1 (Ioo_subset_Icc_self hq.1)).ne'
    equation q hq := N.dampingSlice_equation (σ:=1) ha hq.1
  }
  have hx : (t,m) ∈ Ioo (0:ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨ht,trivial⟩
  have hu := time_hasDerivAt (h₀.differentiableAt (by norm_num))
  have hp := time_hasDerivAt (h₁.differentiableAt (by norm_num))
  have hz := time_hasDerivAt (h₂.differentiableAt (by norm_num))
  have hw := time_hasDerivAt (h₃.differentiableAt one_ne_zero)
  rw [h.equation (t,m) hx] at hu
  rw [h.firstVariation hx] at hp
  rw [h.secondVariation hx] at hz
  rw [h.thirdVariation hx] at hw
  exact ⟨hu,hp,hz,hw⟩

theorem weak_solution_continuous (N : SmoothNormalizedFamily) {a : ℝ}
    (ha : Real.sqrt 3 < a) (m : ℝ) :
    ContinuousOn (fun t => N.weakU a (t,m)) (Icc 0 1) ∧
      ContinuousOn (fun t => N.weakP a (t,m)) (Icc 0 1) ∧
      ContinuousOn (fun t => N.weakZ a (t,m)) (Icc 0 1) ∧
      ContinuousOn (fun t => N.weakW a (t,m)) (Icc 0 1) := by
  have h₀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 4 (N.weakU a) (t,m) :=
    (N.dampingSlice_smooth (σ:=1) ha ht).of_le (by simp)
  have h₁ t ht := dparameter_contDiffAt (n:=3) (h₀ t ht)
  have h₂ t ht := dparameter_contDiffAt (n:=2) (h₁ t ht)
  have h₃ t ht := dparameter_contDiffAt (n:=1) (h₂ t ht)
  have hline (t : ℝ) : ContinuousAt (fun s : ℝ => (s,m)) t :=
    continuousAt_id.prodMk continuousAt_const
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    exact ((h₀ t ht).continuousAt.comp (f:=fun s => (s,m)) (hline t)).continuousWithinAt
  · intro t ht
    exact ((h₁ t ht).continuousAt.comp (f:=fun s => (s,m)) (hline t)).continuousWithinAt
  · intro t ht
    exact ((h₂ t ht).continuousAt.comp (f:=fun s => (s,m)) (hline t)).continuousWithinAt
  · intro t ht
    exact ((h₃ t ht).continuousAt.comp (f:=fun s => (s,m)) (hline t)).continuousWithinAt

private theorem derivative_reflect {f : ℝ → ℝ} {m v : ℝ} (h : HasDerivAt f v (-m)) :
    HasDerivAt (fun x => f (-x)) (-v) m := by
  simpa only [Function.comp_def,id_eq,smul_eq_mul,neg_one_mul] using
    h.scomp m (hasDerivAt_id m).neg

/-- Differentiating the odd shooting mismatch three times gives the sum
of the third variations at the two reflected damping parameters. -/
theorem weak_third_endpoint (N : SmoothNormalizedFamily) {a : ℝ}
    (ha : Real.sqrt 3 < a) (m : ℝ) :
    N.K (m,a)=N.weakW a (1,m)+N.weakW a (1,-m) := by
  have h₀ (x : ℝ) : ContDiffAt ℝ 4 (N.weakU a) (1,x) :=
    (N.dampingSlice_smooth (σ:=1) ha (by norm_num)).of_le (by simp)
  have h₁ x := dparameter_contDiffAt (n:=3) (h₀ x)
  have h₂ x := dparameter_contDiffAt (n:=2) (h₁ x)
  have hu (x : ℝ) : HasDerivAt (fun y => N.weakU a (1,y)) (N.weakP a (1,x)) x :=
    parameter_hasDerivAt ((h₀ x).differentiableAt (by norm_num))
  have hp (x : ℝ) : HasDerivAt (fun y => N.weakP a (1,y)) (N.weakZ a (1,x)) x :=
    parameter_hasDerivAt ((h₁ x).differentiableAt (by norm_num))
  have hz (x : ℝ) : HasDerivAt (fun y => N.weakZ a (1,y)) (N.weakW a (1,x)) x :=
    parameter_hasDerivAt ((h₂ x).differentiableAt (by norm_num))
  have hG : (fun x => N.G (x,a)) = fun x => N.weakU a (1,x)-N.weakU a (1,-x) := by
    funext x
    simp [G,weakU,dampingSlice]
  have hP (x : ℝ) : paramPartial N.G (x,a)=N.weakP a (1,x)+N.weakP a (1,-x) := by
    have h := N.g_parameter_deriv (μ:=x) ha
    rw [hG] at h
    simpa only [sub_neg_eq_add] using h.unique ((hu x).fun_sub (derivative_reflect (hu (-x))))
  have hZ (x : ℝ) : N.J (x,a)=N.weakZ a (1,x)-N.weakZ a (1,-x) := by
    have h := N.first_parameter_deriv (μ:=x) ha
    rw [show (fun y => paramPartial N.G (y,a)) =
      fun y => N.weakP a (1,y)+N.weakP a (1,-y) from funext hP] at h
    simpa only [sub_eq_add_neg] using h.unique ((hp x).fun_add (derivative_reflect (hp (-x))))
  have h := N.second_parameter_deriv (μ:=m) ha
  rw [show (fun y => N.J (y,a)) = fun y => N.weakZ a (1,y)-N.weakZ a (1,-y) from funext hZ] at h
  simpa only [sub_neg_eq_add] using h.unique ((hz m).fun_sub (derivative_reflect (hz (-m))))

#print axioms weak_solution_eqs
#print axioms weak_solution_continuous
#print axioms weak_third_endpoint

end SmoothNormalizedFamily

end

end VdPUnimodality
