import TwoAxisHelicoid.PaperAllHeightComponentsOpen
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology
open scoped Topology Manifold
noncomputable section

/-- In each actual plane section of a raw punctured-torus surface, the
compact components have a finite set of representatives, including at
critical heights. All sufficiently high or low sections have none. -/
theorem PaperSurface.all_heights_finitely_many_compact_components (s : PaperSurface) (F : HelicoidSpatialFrame) :
    ∃ B : ℝ, ∀ c : ℝ, ∃ Q : Finset ((fun q : s.carrier => F.homeo (s.position q) 2) ⁻¹' {c}),
      (B < |c| → Q = ∅) ∧
      ∀ p : (fun q : s.carrier => F.homeo (s.position q) 2) ⁻¹' {c},
        IsCompact (connectedComponent p) → ∃ q ∈ Q, connectedComponent p = connectedComponent q := by
  classical
  let h := fun q : s.carrier => F.homeo (s.position q) 2
  have hc : Continuous h := (continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous)
  obtain ⟨C,cc,detect⟩ := s.compact_core_meets_all_compact_height_components
  obtain ⟨B,bound⟩ := cc.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨B,?_⟩
  intro c
  let L := h ⁻¹' {c}
  have lc : IsClosed L := isClosed_singleton.preimage hc
  let K : Set L := Subtype.val ⁻¹' C
  have kc : IsCompact K := lc.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage cc
  by_cases high : B < |c|
  · refine ⟨∅,fun _ => rfl,?_⟩
    intro p cp
    obtain ⟨q,_,qc⟩ := detect F c p cp
    have bh := bound q.1 qc
    rw [Real.norm_eq_abs,show h q = c from q.property] at bh
    exact False.elim (high.not_ge bh)
  · have covers : K ⊆ ⋃ q : L, connectedComponent q := fun q _ => mem_iUnion.mpr ⟨q,mem_connectedComponent⟩
    obtain ⟨Q,sub⟩ := kc.elim_finite_subcover (fun q : L => connectedComponent q)
      (s.all_height_components_open F c) covers
    refine ⟨Q,fun bad => False.elim (high bad),?_⟩
    intro p cp
    obtain ⟨z,zp,zc⟩ := detect F c p cp
    obtain ⟨q,inQ,zq⟩ := mem_iUnion₂.mp (sub zc)
    exact ⟨q,inQ,(connectedComponent_eq zp).trans (connectedComponent_eq zq).symm⟩
end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.all_heights_finitely_many_compact_components
