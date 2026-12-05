import SensitivityDrift
import Mathlib.Tactic.GCongr

set_option Elab.async false

namespace UnimodalityWeak

open Filter Set
open scoped Topology

noncomputable section

theorem abs_div_pow_le {x u E c : ℝ} (n : ℕ)
    (hc : 0<c) (hu : c≤u) (hE : |x|≤E) : |x/u^n|≤E/c^n := by
  have hp := pow_pos (hc.trans_le hu) n
  rw [abs_div,abs_of_pos hp]
  exact div_le_div₀ ((abs_nonneg _).trans hE) hE (pow_pos hc n) (pow_le_pow_left₀ hc.le hu n)

theorem inv_pow_gap {u U c E : ℝ} (n : ℕ) (hc : 0<c)
    (hu : c≤u) (hU : c≤U) (hgap : |u-U|≤E) :
    |1/u^(n+1)-1/U^(n+1)|≤(n+1:ℕ)*E/c^(n+2) := by
  have hupos := hc.trans_le hu
  have hUpos := hc.trans_le hU
  have hi : |u⁻¹-U⁻¹|≤E/c^2 := by
    rw [← one_div,← one_div,div_sub_div _ _ hupos.ne' hUpos.ne']
    simp only [one_mul,mul_one,abs_div,abs_of_pos (mul_pos hupos hUpos)]
    rw [abs_sub_comm]
    exact div_le_div₀ ((abs_nonneg _).trans hgap) hgap (pow_pos hc 2)
      (by rw [pow_two]; exact mul_le_mul hu hU hc.le hupos.le)
  have hmax : max |u⁻¹| |U⁻¹| ≤ c⁻¹ := by
    rw [max_le_iff,abs_of_pos (inv_pos.mpr hupos),abs_of_pos (inv_pos.mpr hUpos)]
    exact ⟨inv_anti₀ hc hu,inv_anti₀ hc hU⟩
  have hM : 0≤max |u⁻¹| |U⁻¹| := (abs_nonneg _).trans (le_max_left _ _)
  rw [one_div,one_div,← inv_pow,← inv_pow]
  calc
    |u⁻¹^(n+1)-U⁻¹^(n+1)| ≤ |u⁻¹-U⁻¹| * (n+1:ℕ)*(max |u⁻¹| |U⁻¹|)^n := by
      simpa only [Nat.add_sub_cancel] using abs_pow_sub_pow_le (a:=u⁻¹) (b:=U⁻¹) (n:=n+1)
    _ ≤ E/c^2*(n+1:ℕ)*(c⁻¹)^n := by
      have he : 0≤E := (abs_nonneg _).trans hgap
      gcongr
    _ = (n+1:ℕ)*E/c^(n+2) := by
      rw [pow_add c n 2,inv_pow]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

theorem fraction_gap {u U c Eu x X E M : ℝ} (n : ℕ) (hc : 0<c)
    (hu : c≤u) (hU : c≤U) (huerr : |u-U|≤Eu)
    (herr : |x-X|≤E) (hM : |X|≤M) :
    |x/u^(n+1)-X/U^(n+1)| ≤ E/c^(n+1) + M*((n+1:ℕ)*Eu/c^(n+2)) := by
  have hid : x/u^(n+1)-X/U^(n+1) =
      (x-X)/u^(n+1)+X*(1/u^(n+1)-1/U^(n+1)) := by ring
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add (abs_div_pow_le _ hc hu herr) ?_)
  rw [abs_mul]
  exact mul_le_mul hM (inv_pow_gap n hc hu hU huerr) (abs_nonneg _) ((abs_nonneg _).trans hM)

theorem abs_product_gap {x X y Y E F M N : ℝ} (hx : |x-X|≤E) (hy : |y-Y|≤F)
    (hM : |X|≤M) (hN : |Y|≤N) :
    |x*y-X*Y| ≤ E*(N+F)+M*F := by
  rw [show x*y-X*Y=(x-X)*y+X*(y-Y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hybound : |y|≤N+F := by
    calc
      |y| = |Y+(y-Y)| := by ring_nf
      _ ≤ |Y|+|y-Y| := abs_add_le _ _
      _ ≤ N+F := add_le_add hN hy
  exact add_le_add (mul_le_mul hx hybound (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hM hy (abs_nonneg _) ((abs_nonneg _).trans hM))

theorem abs_square_gap {x X E M : ℝ} (hE : |x-X|≤E) (hM : |X|≤M) :
    |x^2-X^2| ≤ (2*M+E)*E := by
  have h := abs_product_gap hE hE hM hM
  convert h using 1 <;> ring

theorem abs_cube_gap {x X E M : ℝ} (hE : |x-X|≤E) (hM : |X|≤M) :
    |x^3-X^3| ≤ (3*M^2+3*M*E+E^2)*E := by
  have hf : |x^2-X^2| ≤ (2*M+E)*E := abs_square_gap hE hM
  have hM2 : |X^2|≤M^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hM _
  have h := abs_product_gap hE hf hM hM2
  convert h using 1 <;> ring

theorem coefficient_error {u U c Eu a A M : ℝ} (hc : 0<c) (hu : c≤u)
    (hU : c≤U) (herr : |u-U|≤Eu) (hA : |A|≤M) (ha : a∈Icc (0:ℝ) 1) :
    |2*a*(1/U^2-1/u^2)*A| ≤ 4*Eu*M/c^3 := by
  have hg : |1/U^2-1/u^2|≤2*Eu/c^3 := by
    simpa using inv_pow_gap 1 hc hU hu (by rw [abs_sub_comm]; exact herr)
  rw [abs_mul,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) ha.1)]
  calc
    2*a*|1/U^2-1/u^2| * |A| ≤ 2*1*(2*Eu/c^3)*M := by
      have hEu : 0≤Eu := (abs_nonneg _).trans herr
      have hscale := mul_le_mul_of_nonneg_left ha.2 (by norm_num : (0:ℝ)≤2)
      exact mul_le_mul (mul_le_mul hscale hg (abs_nonneg _) (by norm_num)) hA
        (abs_nonneg _) (by positivity)
    _ = 4*Eu*M/c^3 := by ring

theorem scaled_gap {k s x M : ℝ}
    (hk : 0≤k) (hs : s∈Icc (0:ℝ) 1) (hx : |x|≤M) : |k*s*x|≤k*M := by
  rw [abs_mul,abs_of_nonneg (mul_nonneg hk hs.1)]
  calc
    k*s*|x| ≤ k*1*M := by
      gcongr
      exact hs.2
    _ = k*M := by ring

structure TimePartition where
  count : ℕ
  node : ℕ → ℝ
  starts : node 0 = 0
  bounded : ∀ j ≤ count, node j ∈ Icc (0:ℝ) 1
  ordered : ∀ j < count, node j ≤ node (j+1)
  cover : ∀ x ∈ Icc (0:ℝ) 1, ∃ j < count, x ∈ Icc (node j) (node (j+1))

/-- The factor of time kills the initial weighted error even if the
candidate does not have the exact initial value. -/
theorem error_on_partition (P : TimePartition) {e d f : ℝ→ℝ} {K : ℝ} (hK : 0≤K)
    (he : ContinuousOn e (Icc 0 1))
    (hd : ∀ j < P.count, ∀ t ∈ Ioo (P.node j) (P.node (j+1)), 0≤d t)
    (hf : ∀ j < P.count, ∀ t ∈ Ioo (P.node j) (P.node (j+1)), |f t|≤K)
    (hder : ∀ j < P.count, ∀ t ∈ Ioo (P.node j) (P.node (j+1)),
      HasDerivAt (fun s => s*e s) (-d t*(t*e t)+f t) t) :
    ∀ t ∈ Icc (0:ℝ) 1, |e t|≤K := by
  have hc : ContinuousOn (fun t => t*e t) (Icc 0 1) := continuous_id.continuousOn.mul he
  have hw := weighted_drift_on_cover hK P.starts (show (0:ℝ)*e 0=0 by simp)
    P.bounded P.ordered P.cover hc hder hd hf
  have hpos (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) := unweight_error ht.1 (hw t ⟨ht.1.le,ht.2⟩)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hz|hp
  · subst t
    have hinc : Ioc (0:ℝ) 1 ⊆ Icc 0 1 := fun _ h => ⟨h.1.le,h.2⟩
    have hlim := ((he 0 ⟨le_rfl,zero_le_one⟩).mono hinc).abs.tendsto
    rw [nhdsWithin_Ioc_eq_nhdsGT (show (0:ℝ)<1 by norm_num)] at hlim
    have hset : Ioc (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT (show (0:ℝ)<1 by norm_num)]
      exact self_mem_nhdsWithin
    exact le_of_tendsto hlim (eventually_of_mem hset hpos)
  · exact hpos t ⟨hp,ht.2⟩

#print axioms inv_pow_gap
#print axioms fraction_gap
#print axioms error_on_partition

end

end UnimodalityWeak
