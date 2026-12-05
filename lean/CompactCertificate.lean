module

public import CertificateEndpoint
public import CoverSoundness

@[expose] public section

namespace OdaniUnimodal.Replay

open Set

noncomputable section

/-- The continuum data used when interpreting the compact certificate.
The amplitude parameter is the squared amplitude. -/
structure ShootFamily where
  profile : ∀ (β μ : ℝ) (σ : ℤ), 3 < β → VariationProfile β μ σ
  firstDerivative : ∀ (β : ℝ) (hb : 3 < β) (μ : ℝ),
    HasDerivAt
      (fun m => (profile β m 1 hb).u.val 1-(profile β m (-1) hb).u.val 1)
      ((profile β μ 1 hb).r.val 1-(profile β μ (-1) hb).r.val 1) μ

def ShootFamily.mismatch (F : ShootFamily) (β : ℝ) (hb : 3 < β) (μ : ℝ) : ℝ :=
  (F.profile β μ 1 hb).u.val 1-(F.profile β μ (-1) hb).u.val 1

def ShootFamily.first (F : ShootFamily) (β : ℝ) (hb : 3 < β) (μ : ℝ) : ℝ :=
  (F.profile β μ 1 hb).r.val 1-(F.profile β μ (-1) hb).r.val 1

def ShootFamily.second (F : ShootFamily) (β : ℝ) (hb : 3 < β) (μ : ℝ) : ℝ :=
  (F.profile β μ 1 hb).s.val 1-(F.profile β μ (-1) hb).s.val 1

theorem beta_lo_of_meta {m : Cell} (h : validMeta m = true) : 3 < betaTick m.betaLo := by
  have hv : 0 < m.lo ∧ m.lo < m.hi ∧ 3*X < m.betaLo ∧ m.betaLo < m.betaHi ∧ m.mode ≤ 2 :=
    of_decide_eq_true h
  apply (lt_div_iff₀ (by norm_num [X])).mpr
  exact_mod_cast hv.2.2.1

private def ShootFamily.asCell (F : ShootFamily) (m : Cell) (σ : ℤ) (β μ : ℝ)
    (hb : 3 < β) (hL : 3 < betaTick m.betaLo) (hH : 3 < betaTick m.betaHi) :
    CellProfiles m σ β μ where
  main := F.profile β μ σ hb
  lowerMidpoint := (F.profile (betaTick m.betaLo) (muTick (midpoint m)) σ hL).toSpeedProfile
  upperMidpoint := (F.profile (betaTick m.betaHi) (muTick (midpoint m)) σ hH).toSpeedProfile

structure CellConsequences (F : ShootFamily) (m : Cell) : Prop where
  lowerDomain : 3 < betaTick m.betaLo
  upperDomain : 3 < betaTick m.betaHi
  bracket : ∀ μ ∈ Icc (muTick m.lo) (muTick m.hi),
    F.mismatch (betaTick m.betaLo) lowerDomain μ < 0 ∧
      0 < F.mismatch (betaTick m.betaHi) upperDomain μ
  signs : ∀ μ ∈ Icc (muTick m.lo) (muTick m.hi),
    ∀ β ∈ Icc (betaTick m.betaLo) (betaTick m.betaHi), ∀ hb : 3 < β,
      (m.mode=0 → F.first β hb μ < 0) ∧
      (m.mode=1 → 0 < F.second β hb μ) ∧
      (m.mode=2 → 0 < F.first β hb μ)

theorem acceptedCell_consequences (F : ShootFamily) {m : Cell} (hc : AcceptedCell m) :
    CellConsequences F m := by
  obtain ⟨hmeta,b,hb,hel⟩ := acceptedCell_enclosure hc
  have hv : 0 < m.lo ∧ m.lo < m.hi ∧ 3*X < m.betaLo ∧ m.betaLo < m.betaHi ∧ m.mode ≤ 2 :=
    of_decide_eq_true hmeta
  have hbL := beta_lo_of_meta hmeta
  have hbR := hbL.trans_le (betaTick_mono hv.2.2.2.1.le)
  have hmc := midpoint_between hv.2.1.le
  have hmc' : muTick (midpoint m) ∈ Icc (muTick m.lo) (muTick m.hi) :=
    ⟨muTick_mono hmc.1,muTick_mono hmc.2⟩
  have hleft : betaTick m.betaLo ∈ Icc (betaTick m.betaLo) (betaTick m.betaHi) :=
    ⟨le_rfl,betaTick_mono hv.2.2.2.1.le⟩
  have hright : betaTick m.betaHi ∈ Icc (betaTick m.betaLo) (betaTick m.betaHi) := ⟨hleft.2,le_rfl⟩
  let minus β μ hβ := F.asCell m (-1) β μ hβ hbL hbR
  let plus β μ hβ := F.asCell m 1 β μ hβ hbL hbR
  have hEn (β μ : ℝ) (hβ : 3 < β)
      (hbox : β ∈ Icc (betaTick m.betaLo) (betaTick m.betaHi))
      (hmu : μ ∈ Icc (muTick m.lo) (muTick m.hi)) :
      EndpointEnclosures (minus β μ hβ) (plus β μ hβ) b :=
    hel hbox hmu _ _
  refine ⟨hbL,hbR,?_,?_⟩
  · intro μ hμ
    exact OdaniUnimodal.root_tube_from_midpoint
      (fun t _ => (F.firstDerivative _ hbL t).continuousAt.continuousWithinAt)
      (fun t _ => (F.firstDerivative _ hbR t).continuousAt.continuousWithinAt)
      (fun t _ => F.firstDerivative _ hbL t) (fun t _ => F.firstDerivative _ hbR t)
      (fun t ht => (hEn _ t hbL hleft (Ioo_subset_Icc_self ht)).first)
      (fun t ht => (hEn _ t hbR hright (Ioo_subset_Icc_self ht)).first)
      hmc' hμ (midpoint_distance hμ)
      (hEn _ _ hbL hleft hmc').leftMismatch (hEn _ _ hbL hleft hmc').rightMismatch
      hb.leftGap hb.rightGap
  · intro μ hμ β hb' hβ
    have h := hEn β μ hβ hb' hμ
    exact ⟨fun hm => h.first.2.trans_lt (hb.inc hm),
      fun hm => (hb.trans hm).trans_le (h.second hm),
      fun hm => (hb.dec hm).trans_le h.first.1⟩

theorem CellConsequences.root_signs {F : ShootFamily} {m : Cell} (hc : CellConsequences F m)
    {μ β : ℝ} (hmono : ∀ {a b} (ha : 3 < a) (hb : 3 < b), a < b →
      F.mismatch a ha μ < F.mismatch b hb μ)
    (hμ : μ ∈ Icc (muTick m.lo) (muTick m.hi)) (hb : 3 < β)
    (hroot : F.mismatch β hb μ = 0) :
    (m.mode=0 → F.first β hb μ < 0) ∧
    (m.mode=1 → 0 < F.second β hb μ) ∧ (m.mode=2 → 0 < F.first β hb μ) := by
  obtain ⟨hl,hh⟩ := hc.bracket μ hμ
  have hβ : β ∈ Icc (betaTick m.betaLo) (betaTick m.betaHi) := by
    constructor
    · by_contra! hn
      have h := hmono hb hc.lowerDomain hn
      linarith
    · by_contra! hn
      have h := hmono hc.upperDomain hb hn
      linarith
  exact hc.signs μ hμ β hβ hb

theorem coverPass_real_closed {cells : List Cell} {l r a b : ℤ} {μ : ℝ}
    (h : coverPass l r a b cells = true) (hμ : μ ∈ Icc (muTick l) (muTick r)) :
    ∃ c ∈ cells, μ ∈ Icc (muTick c.lo) (muTick c.hi) ∧ modePass c a b = true := by
  simp only [coverPass, Bool.and_eq_true, decide_eq_true_eq] at h
  have hM : 0 < (M:ℝ) := by norm_num [M]
  have hmulL : (l:ℝ) ≤ μ*(M:ℝ) := (div_le_iff₀ hM).mp hμ.1
  have hmulH : μ*(M:ℝ) ≤ (r:ℝ) := (le_div_iff₀ hM).mp hμ.2
  have ht : (l:ℝ) < (r:ℝ) := by exact_mod_cast h.1.1
  have build (c : Cell) (hc : c ∈ cells) (hl : (c.lo:ℝ) ≤ μ*(M:ℝ))
      (hh : μ*(M:ℝ) ≤ (c.hi:ℝ)) (hm : modePass c a b = true) :
      ∃ c ∈ cells, μ ∈ Icc (muTick c.lo) (muTick c.hi) ∧ modePass c a b = true :=
    ⟨c,hc,⟨(div_le_iff₀ hM).mpr hl,(le_div_iff₀ hM).mpr hh⟩,hm⟩
  rcases lt_or_eq_of_le hmulL with hL | hL
  · obtain ⟨c,hc,hl,hr,hm⟩ := coverWalk_backward h.2 hL hmulH
    exact build c hc hl.le hr hm
  · obtain ⟨c,hc,hl,hr,hm⟩ := coverWalk_forward h.2 hmulL (hL ▸ ht)
    exact build c hc hl hr.le hm

#print axioms acceptedCell_consequences
#print axioms CellConsequences.root_signs
#print axioms coverPass_real_closed

end

end OdaniUnimodal.Replay
