import AmplitudeIdentification
import CompactFlankCover

namespace VdPUnimodality

open Set

/-- The amplitudes of physical periodic van der Pol solutions have a
single strict maximum, with strictly monotone branches on both sides. -/
theorem physicalAmplitude_strictUnimodality :
    ∃ A : ℝ → ℝ, (∀ m > 0, IsVdpAmplitude m (A m)) ∧
      ∃ peak ∈ Ioo (16/5 : ℝ) (17/5), deriv A peak=0 ∧
        StrictMonoOn A (Ioc 0 peak) ∧ StrictAntiOn A (Ici peak) ∧
        IsPositivePeak A peak ∧ (∀ ν, IsPositivePeak A ν → ν=peak) :=
  physicalAmplitude_strictUnimodality_from_flanks compact_flanks_accepted

#print axioms physicalAmplitude_strictUnimodality

theorem identifiedAmplitude_strictUnimodality (A : ℝ → ℝ)
    (identity : ∀ m>0, ∀ a, IsVdpAmplitude m a → a=A m) :
    ∃ peak ∈ Ioo (16/5 : ℝ) (17/5), deriv A peak=0 ∧
      StrictMonoOn A (Ioc 0 peak) ∧ StrictAntiOn A (Ici peak) ∧
      IsPositivePeak A peak ∧ (∀ ν, IsPositivePeak A ν → ν=peak) :=
  identifiedAmplitude_strictUnimodality_from_flanks compact_flanks_accepted A identity

#print axioms identifiedAmplitude_strictUnimodality

/-- Under classical periodic-orbit uniqueness, the function is exactly the
amplitude of the unique orbit for each positive damping. -/
theorem uniqueOrbitAmplitude_strictUnimodality
    (hunique : ∀ m > 0, VdpPeriodicOrbitsUnique m) :
    ∃ A : ℝ → ℝ, (∀ m > 0, ∀ a, IsVdpAmplitude m a ↔ a = A m) ∧
      ∃ peak ∈ Ioo (16/5 : ℝ) (17/5), deriv A peak = 0 ∧
        StrictMonoOn A (Ioc 0 peak) ∧ StrictAntiOn A (Ici peak) ∧
        IsPositivePeak A peak ∧ (∀ ν, IsPositivePeak A ν → ν = peak) := by
  obtain ⟨A, hA, hpeak⟩ := physicalAmplitude_strictUnimodality
  refine ⟨A, ?_, hpeak⟩
  intro m hm a
  constructor
  · exact fun ha => vdpAmplitude_eq_of_unique_periodic_orbit (hunique m hm) ha (hA m hm)
  · rintro rfl
    exact hA m hm

#print axioms uniqueOrbitAmplitude_strictUnimodality

end VdPUnimodality
