module

public import CompactFlankMetadata
public import FlankBank01Cover
public import FlankBank02Cover
public import FlankBank03Cover
public import FlankBank05Cover
public import FlankBank06Cover
public import FlankBank07Cover

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VdPUnimodality

open OdaniUnimodal.Replay

private theorem witnesses_cover :
    compactGrid.filter (fun c => decide (c.mode ≠ 1)) =
      FlankBank01Cover ++ (FlankBank02Cover ++ (FlankBank03Cover ++ (FlankBank05Cover ++ (FlankBank06Cover ++ (FlankBank07Cover))))) := by
  rw [compactFlankRows_match]
  decide +kernel

theorem compact_flanks_accepted : ∀ c ∈ compactGrid, c.mode ≠ 1 → AcceptedCell c := by
  intro c hc hmode
  have h : c ∈ compactGrid.filter (fun c => decide (c.mode ≠ 1)) :=
    List.mem_filter.mpr ⟨hc, by simp [hmode]⟩
  simp only [witnesses_cover,List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact FlankBank01Cover_accepted h0
  · exact FlankBank02Cover_accepted h1
  · exact FlankBank03Cover_accepted h2
  · exact FlankBank05Cover_accepted h3
  · exact FlankBank06Cover_accepted h4
  · exact FlankBank07Cover_accepted h5

#print axioms compact_flanks_accepted

end VdPUnimodality
