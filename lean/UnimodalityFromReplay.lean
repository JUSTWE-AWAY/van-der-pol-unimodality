import CanonicalFamily
import StrongBrackets

namespace VdPUnimodality

open Set

/-- Strict unimodality of a physical periodic-orbit amplitude follows from
the compact flank replays and the real weak-end third-variation bound. -/
theorem physicalAmplitude_strictUnimodality_from_replay
    (hf : FlanksAccepted) (hw : canonicalFamily.WeakThirdBound) :
    ∃ A : ℝ → ℝ, (∀ m > 0, IsVdpAmplitude m (A m)) ∧
      ∃ peak ∈ Ioo (16/5 : ℝ) (17/5), deriv A peak=0 ∧
        StrictMonoOn A (Ioc 0 peak) ∧ StrictAntiOn A (Ici peak) ∧
        IsPositivePeak A peak ∧ (∀ ν, IsPositivePeak A ν → ν=peak) :=
  physicalAmplitude_strictUnimodality_from_certificates canonicalFamily hf hw

#print axioms physicalAmplitude_strictUnimodality_from_replay

end VdPUnimodality
