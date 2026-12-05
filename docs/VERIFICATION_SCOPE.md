# Verification scope

## Mathematical statement

The manuscript proves that the unique van der Pol limit cycle has a
differentiable amplitude \(A(\mu)\) for \(\mu>0\). There is one critical point
in \((16/5,17/5)\). The derivative is strictly positive before it and strictly
negative after it. The second derivative at the critical point is strictly
negative. The proof uses classical periodic-orbit uniqueness and exact
rational certificates.

## Lean statements

[Unimodality.lean](../lean/Unimodality.lean) derives three conclusions.

- physicalAmplitude_strictUnimodality constructs an amplitude function
  from nonconstant periodic solutions of the actual van der Pol equation.
  It proves strict increase up to a unique peak, strict decrease thereafter,
  the same peak enclosure, and a zero derivative at the peak.
- identifiedAmplitude_strictUnimodality transfers the result to a
  prescribed function satisfying the stated pointwise amplitude identity.
- uniqueOrbitAmplitude_strictUnimodality takes classical phase-space
  periodic-orbit uniqueness as an explicit premise and identifies the
  amplitude of the unique orbit.

The final Lean statements express monotonicity and the peak. The strict
derivative signs on the full branches and the peak's second derivative are
included in the mathematical statement in the manuscript.

## Certificate coverage

- [Actual physical shots and first hits](../lean/CanonicalFamily.lean).
- [Weak damping through \(1/4\)](../lean/WeakQuarterCertificate.lean).
- [All 638 compact flank cells](../lean/CompactFlankCover.lean) and
  [eight peak cells](../lean/PeakCertificateSound.lean).
- [Strong damping from \(20\)](../lean/StrongBrackets.lean).

The Lean proofs replay exact arithmetic in the kernel. The frozen proof package
was recompiled independently of the primary workflow: 786 of 786 compilation
units and 646 of 646 cell certificates passed, with nine exact arithmetic checks.
This result describes the frozen formal sources, not peer review of the paper.
See [replay instructions](../README.md) for a build from these sources and pinned
third-party dependencies.
