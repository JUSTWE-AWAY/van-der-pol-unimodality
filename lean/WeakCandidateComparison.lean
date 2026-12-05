import WeakSolution
import WeakErrorEstimates

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace VdPUnimodality

open Set UnimodalityWeak OdaniUnimodal.Replay

noncomputable section

structure WeakErrorBudget where
  speedLower : ℝ
  denomLower : ℝ
  firstMax : ℝ
  secondMax : ℝ
  thirdMax : ℝ
  speedError : ℝ
  firstError : ℝ
  secondError : ℝ
  thirdError : ℝ
  speedLower_pos : 0 < speedLower
  denomLower_pos : 0 < denomLower
  speedError_nonneg : 0 ≤ speedError
  firstError_nonneg : 0 ≤ firstError
  secondError_nonneg : 0 ≤ secondError
  thirdError_nonneg : 0 ≤ thirdError
  denominator_transfer : denomLower ≤ speedLower - speedError
  bound0 : d0Max / speedLower ≤ speedError
  bound1 : d1Max / denomLower^2 + 4*speedError*firstMax/denomLower^3 ≤ firstError
  bound2 : d2Max / denomLower^3 + 4*speedError*secondMax/denomLower^3 +
    4*(2*firstMax+firstError)*firstError/denomLower^3 +
    12*firstMax^2*speedError/denomLower^4 ≤ secondError
  bound3 : d3Max / denomLower^4 + 4*speedError*thirdMax/denomLower^3 +
    12*(firstError*(secondMax+secondError)+firstMax*secondError)/denomLower^3 +
    36*firstMax*secondMax*speedError/denomLower^4 +
    12*(3*firstMax^2+3*firstMax*firstError+firstError^2)*firstError/denomLower^4 +
    48*firstMax^3*speedError/denomLower^5 ≤ thirdError

/-- Real meaning of a weak-end polynomial candidate for a fixed parameter
pair. The defects use the denominator-cleared normalization in the data. -/
structure WeakApproximation (B : WeakErrorBudget) (a m : ℝ) where
  grid : TimePartition
  U : ℝ → ℝ
  P : ℝ → ℝ
  Z : ℝ → ℝ
  W : ℝ → ℝ
  D : Fin 4 → ℝ → ℝ
  uCont : ContinuousOn U (Icc 0 1)
  pCont : ContinuousOn P (Icc 0 1)
  zCont : ContinuousOn Z (Icc 0 1)
  wCont : ContinuousOn W (Icc 0 1)
  uBound : ∀ t ∈ Icc 0 1, B.speedLower ≤ U t
  pBound : ∀ t ∈ Icc 0 1, |P t| ≤ B.firstMax
  zBound : ∀ t ∈ Icc 0 1, |Z t| ≤ B.secondMax
  wBound : ∀ t ∈ Icc 0 1, |W t| ≤ B.thirdMax
  defects : ∀ j < grid.count, ∀ t ∈ Ioo (grid.node j) (grid.node (j+1)),
    |D 0 t| ≤ d0Max ∧ |D 1 t| ≤ d1Max ∧ |D 2 t| ≤ d2Max ∧ |D 3 t| ≤ d3Max
  derivatives : ∀ j < grid.count, ∀ t ∈ Ioo (grid.node j) (grid.node (j+1)),
    HasDerivAt U (shootDrift t (U t)+m*firstForcing (a^2) 1 t+D 0 t/(t*U t)) t ∧
      HasDerivAt P (linShoot t (U t)*P t+firstForcing (a^2) 1 t+D 1 t/(t*(U t)^2)) t ∧
      HasDerivAt Z (linShoot t (U t)*Z t+4*(1-t^2)*(P t)^2/(t*(U t)^3)+D 2 t/(t*(U t)^3)) t ∧
      HasDerivAt W (linShoot t (U t)*W t+12*(1-t^2)*P t*Z t/(t*(U t)^3)-
        12*(1-t^2)*(P t)^3/(t*(U t)^4)+D 3 t/(t*(U t)^4)) t

private theorem global_time (Q : TimePartition) {j : ℕ} (hj : j<Q.count) {t : ℝ}
    (ht : t∈Ioo (Q.node j) (Q.node (j+1))) : t∈Ioo (0:ℝ) 1 :=
  ⟨(Q.bounded j hj.le).1.trans_lt ht.1,(ht.2.trans_le (Q.bounded (j+1) (by omega)).2)⟩

private theorem time_factor {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) : 1-t^2∈Icc (0:ℝ) 1 := by
  have ht2 : t^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ ht.1.le ht.2.le 2
  exact ⟨sub_nonneg.mpr ht2,sub_le_self _ (sq_nonneg _)⟩

private theorem speed_weighted {t A D : ℝ} {u U : ℝ → ℝ}
    (ht : 0<t) (hu : 0<u t) (hU : 0<U t)
    (hd : HasDerivAt u (shootDrift t (u t)+A) t)
    (hD : HasDerivAt U (shootDrift t (U t)+A+D/(t*U t)) t) :
    HasDerivAt (fun s => s*(u s-U s))
      (-(2*(1-t^2)/(t*u t*U t))*(t*(u t-U t))-D/U t) t := by
  convert (hasDerivAt_id t).mul (hd.fun_sub hD) using 1
  · rfl
  · simp only [id_eq,one_mul,shootDrift]
    field_simp [ht.ne',hu.ne',hU.ne']
    ring

private theorem abs_sub_pair (x y : ℝ) : |x-y|≤|x|+|y| := by
  simpa only [sub_eq_add_neg,abs_neg] using (abs_add_le x (-y))

private theorem speed_from_error {B : WeakErrorBudget} {u U : ℝ} (hc : B.denomLower ≤ B.speedLower-B.speedError)
    (hU : B.speedLower≤U) (herr : |u-U|≤B.speedError) : B.denomLower≤u := by
  have h := (abs_le.mp herr).1
  linarith

/-- Uniform error for each component, up to the true third damping
variation. The initial weighted errors vanish and all seams are included. -/
theorem weak_approximation_errors (N : SmoothNormalizedFamily) {a m : ℝ}
    (ha : Real.sqrt 3<a) {B : WeakErrorBudget} (C : WeakApproximation B a m) :
    ∀ t∈Icc (0:ℝ) 1, |N.weakU a (t,m)-C.U t|≤B.speedError ∧
      |N.weakP a (t,m)-C.P t|≤B.firstError ∧ |N.weakZ a (t,m)-C.Z t|≤B.secondError ∧
      |N.weakW a (t,m)-C.W t|≤B.thirdError := by
  let u := fun t => N.weakU a (t,m)
  let p := fun t => N.weakP a (t,m)
  let z := fun t => N.weakZ a (t,m)
  let w := fun t => N.weakW a (t,m)
  obtain ⟨hucont,hpcont,hzcont,hwcont⟩ := N.weak_solution_continuous ha m
  have hL := B.speedLower_pos
  have hc := B.denomLower_pos
  have hLU := B.denominator_transfer
  have hrecU := B.bound0
  have hrecP := B.bound1
  have hrecZ := B.bound2
  have hrecW := B.bound3
  have hcL : B.denomLower ≤ B.speedLower := hLU.trans (sub_le_self _ B.speedError_nonneg)
  have hupos (t : ℝ) (ht : t∈Icc 0 1) : 0<u t := N.positive (-1*m) a ha t ht
  have hC (t : ℝ) (ht : t∈Icc 0 1) := C.uBound t ht
  have hCpos (t : ℝ) (ht : t∈Icc 0 1) := hL.trans_le (hC t ht)
  have hUE : ∀ t∈Icc (0:ℝ) 1, |u t-C.U t|≤B.speedError := by
    apply error_on_partition C.grid (e:=fun t => u t-C.U t)
      (d:=fun t => 2*(1-t^2)/(t*u t*C.U t)) (f:=fun t => -C.D 0 t/C.U t)
      B.speedError_nonneg (hucont.sub C.uCont)
    · intro j hj t ht
      have h := global_time C.grid hj ht
      have hh := Ioo_subset_Icc_self h
      exact div_nonneg (mul_nonneg (by norm_num) (time_factor h).1)
        (mul_nonneg (mul_nonneg h.1.le (hupos t hh).le) (hCpos t hh).le)
    · intro j hj t ht
      have h := Ioo_subset_Icc_self (global_time C.grid hj ht)
      have hdef := (C.defects j hj t ht).1
      have hb := abs_div_pow_le 1 hL (hC t h) hdef
      rw [neg_div,abs_neg]
      simp only [pow_one] at hb
      exact hb.trans hrecU
    · intro j hj t ht
      have h := global_time C.grid hj ht
      have hh := Ioo_subset_Icc_self h
      have hd := speed_weighted h.1 (hupos t hh) (hCpos t hh) (N.weak_solution_eqs ha h).1
        (C.derivatives j hj t ht).1
      simpa only [sub_eq_add_neg,neg_div] using hd
  have hcu (t : ℝ) (ht : t∈Icc 0 1) := speed_from_error hLU (hC t ht) (hUE t ht)
  have hcU (t : ℝ) (ht : t∈Icc 0 1) := hcL.trans (hC t ht)
  have hDamp (j : ℕ) (hj : j<C.grid.count) (t : ℝ)
      (ht : t∈Ioo (C.grid.node j) (C.grid.node (j+1))) : 0≤weightedDamping t (u t) :=
    let h := global_time C.grid hj ht
    weightedDamping_nonneg (u:=u t) h.1 h.2.le
  let linearForce (A : ℝ→ℝ) (t : ℝ) :=
    2*(1-t^2)*(1/(C.U t)^2-1/(u t)^2)*A t
  have hLinear {A : ℝ→ℝ} {M t : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hA : |A t|≤M) :
      |linearForce A t|≤4*B.speedError*M/B.denomLower^3 :=
    let h := Ioo_subset_Icc_self ht
    coefficient_error hc (hcu t h) (hcU t h) (hUE t h) hA (time_factor ht)
  have hPE : ∀ t∈Icc (0:ℝ) 1, |p t-C.P t|≤B.firstError := by
    apply error_on_partition C.grid (e:=fun t => p t-C.P t) (d:=fun t => weightedDamping t (u t))
      (f:=fun t => linearForce C.P t-C.D 1 t/(C.U t)^2)
      B.firstError_nonneg (hpcont.sub C.pCont) hDamp
    · intro j hj t ht
      have h := global_time C.grid hj ht
      have hh := Ioo_subset_Icc_self h
      have hb := abs_div_pow_le 2 hc (hcU t hh) (C.defects j hj t ht).2.1
      exact (abs_sub_pair _ _).trans ((add_le_add (hLinear h (C.pBound t hh)) hb).trans
        (by rw [add_comm]; exact hrecP))
    · intro j hj t ht
      have h := global_time C.grid hj ht
      have hh := Ioo_subset_Icc_self h
      have hd := p_weighted_drift h.1 (hupos t hh) (hCpos t hh)
        (N.weak_solution_eqs (m:=m) ha h).2.1 (C.derivatives j hj t ht).2.1
      convert hd using 1
      unfold linearForce
      ring
  have hZE : ∀ t∈Icc (0:ℝ) 1, |z t-C.Z t|≤B.secondError := by
    apply error_on_partition C.grid (e:=fun t => z t-C.Z t) (d:=fun t => weightedDamping t (u t))
      (f:=fun t => linearForce C.Z t+
        4*(1-t^2)*((p t)^2/(u t)^3-(C.P t)^2/(C.U t)^3)-C.D 2 t/(C.U t)^3)
      B.secondError_nonneg (hzcont.sub C.zCont) hDamp
    · intro j hj t ht
      have h := global_time C.grid hj ht
      have hh := Ioo_subset_Icc_self h
      have hb := abs_div_pow_le 3 hc (hcU t hh) (C.defects j hj t ht).2.2.1
      have hP2 : |(C.P t)^2|≤B.firstMax^2 := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (C.pBound t hh) 2
      have hp := fraction_gap 2 hc (hcu t hh) (hcU t hh) (hUE t hh)
        (abs_square_gap (hPE t hh) (C.pBound t hh)) hP2
      have hs := scaled_gap (by norm_num : (0:ℝ)≤4) (time_factor h) hp
      have he := (abs_sub_pair _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (hLinear h (C.zBound t hh)) hs)) hb)
      refine he.trans ?_
      convert hrecZ using 1
      push_cast
      ring
    · intro j hj t ht
      have h := global_time C.grid hj ht
      have hh := Ioo_subset_Icc_self h
      have hz := (N.weak_solution_eqs (m:=m) ha h).2.2.1
      have hz' : HasDerivAt z (linShoot t (u t)*z t+4*(1-t^2)*(p t)^2/(t*(u t)^3)) t := by
        convert hz using 1
        change _ = drift_u t (u t)*z t+drift_uu t (u t)*(p t)^2
        unfold linShoot drift_u drift_uu
        ring
      have hd := z_weighted_drift h.1 (hupos t hh) (hCpos t hh) hz'
        (C.derivatives j hj t ht).2.2.1
      convert hd using 1
      unfold linearForce
      ring
  have hWE : ∀ t∈Icc (0:ℝ) 1, |w t-C.W t|≤B.thirdError := by
    apply error_on_partition C.grid (e:=fun t => w t-C.W t) (d:=fun t => weightedDamping t (u t))
      (f:=fun t => linearForce C.W t+
        12*(1-t^2)*(p t*z t/(u t)^3-C.P t*C.Z t/(C.U t)^3)-
        12*(1-t^2)*((p t)^3/(u t)^4-(C.P t)^3/(C.U t)^4)-C.D 3 t/(C.U t)^4)
      B.thirdError_nonneg (hwcont.sub C.wCont) hDamp
    · intro j hj t ht
      have h := global_time C.grid hj ht
      have hh := Ioo_subset_Icc_self h
      have hb := abs_div_pow_le 4 hc (hcU t hh) (C.defects j hj t ht).2.2.2
      have hPZ : |C.P t*C.Z t|≤B.firstMax*B.secondMax := by
        rw [abs_mul]
        exact mul_le_mul (C.pBound t hh) (C.zBound t hh) (abs_nonneg _)
          ((abs_nonneg _).trans (C.pBound t hh))
      have hP3 : |(C.P t)^3|≤B.firstMax^3 := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (C.pBound t hh) 3
      have h_PZ := fraction_gap 2 hc (hcu t hh) (hcU t hh) (hUE t hh)
        (abs_product_gap (hPE t hh) (hZE t hh) (C.pBound t hh) (C.zBound t hh)) hPZ
      have h_P3 := fraction_gap 3 hc (hcu t hh) (hcU t hh) (hUE t hh)
        (abs_cube_gap (hPE t hh) (C.pBound t hh)) hP3
      have hs := scaled_gap (by norm_num : (0:ℝ)≤12) (time_factor h) h_PZ
      have hs' := scaled_gap (by norm_num : (0:ℝ)≤12) (time_factor h) h_P3
      have he := (abs_sub_pair _ _).trans (add_le_add
        ((abs_sub_pair _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add (hLinear h (C.wBound t hh)) hs)) hs')) hb)
      refine he.trans ?_
      convert hrecW using 1
      push_cast
      ring
    · intro j hj t ht
      have h := global_time C.grid hj ht
      have hh := Ioo_subset_Icc_self h
      have hw := (N.weak_solution_eqs (m:=m) ha h).2.2.2
      have hw' : HasDerivAt w
          (linShoot t (u t)*w t+12*(1-t^2)*p t*z t/(t*(u t)^3)-
            12*(1-t^2)*(p t)^3/(t*(u t)^4)) t := by
        convert hw using 1
        change _ = drift_u t (u t)*w t+3*drift_uu t (u t)*p t*z t+drift_uuu t (u t)*(p t)^3
        unfold linShoot drift_u drift_uu drift_uuu
        ring
      have hd := w_weighted_drift h.1 (hupos t hh) (hCpos t hh) hw'
        (C.derivatives j hj t ht).2.2.2
      convert hd using 1
      unfold linearForce
      ring
  exact fun t ht => ⟨hUE t ht,hPE t ht,hZE t ht,hWE t ht⟩

theorem weak_endpoint_from_approximations (N : SmoothNormalizedFamily)
    {a m L U : ℝ} (ha : Real.sqrt 3<a) {B : WeakErrorBudget}
    (C : WeakApproximation B a m) (D : WeakApproximation B a (-m))
    (hL : L≤C.W 1+D.W 1) (hU : C.W 1+D.W 1≤U) :
    L-2*B.thirdError≤N.K (m,a) ∧ N.K (m,a)≤U+2*B.thirdError := by
  have hC := (weak_approximation_errors N ha C 1 (by norm_num)).2.2.2
  have hD := (weak_approximation_errors N ha D 1 (by norm_num)).2.2.2
  rw [N.weak_third_endpoint ha]
  exact reflected_endpoint_band hC hD hL hU

#print axioms weak_approximation_errors
#print axioms weak_endpoint_from_approximations

end

end VdPUnimodality
