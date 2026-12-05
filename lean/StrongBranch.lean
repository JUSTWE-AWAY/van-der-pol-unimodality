module

public import StrongSpeedEnvelope

@[expose] public section

open Set

namespace VdpStrong

/-- Abstract shooting solution on s=A−x∈[0,A]. The scalar speed and its
ε-sensitivity are continuous at the zero-speed departure; the ODE is
asserted only at interior points. Existence and interpretation of these
functions for the original van der Pol family are separate ODE facts. -/
structure ShootingBranch (eps A sigma : ℝ) where
  p : ℝ → ℝ
  z : ℝ → ℝ
  p_cont : ContinuousOn p (Icc (0:ℝ) A)
  z_cont : ContinuousOn z (Icc (0:ℝ) A)
  p_zero : p 0=0
  z_zero : z 0=0
  p_pos : ∀ s ∈ Ioo (0:ℝ) A, 0<p s
  p_ode : ∀ s ∈ Ioo (0:ℝ) A,
    HasDerivAt p (eps*(A-s)/p s+sigma*((A-s)^2-1)) s
  z_ode : ∀ s ∈ Ioo (0:ℝ) A,
    HasDerivAt z ((A-s)/p s-eps*(A-s)*z s/(p s)^2) s

end VdpStrong
