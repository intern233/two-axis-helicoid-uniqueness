import TwoAxisHelicoid.PaperCoercivePrimitiveFillsOriginalAtlas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- A failure of the prescribed original one-point filling gives a
positive-radius genuine annular collar, with both cofinal directions. -/
theorem raw_nonfillable_surface_has_finite_modulus_collar {M:Set E3}
    (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} 
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)) :
    letI:=S
    ∃d:OpenPartialHomeomorph M ℂ,∃r R:ℝ,0<r ∧ r<R ∧ d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      IsCompact d.sourceᶜ ∧ d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} ∧
      Tendsto (fun p=>‖d p‖) (cocompact M) (𝓝 r) ∧
      ∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K := by
  let _:=S
  let _:=hS.1
  obtain ⟨s,hs⟩:=hM
  have ei:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=ei.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  obtain ⟨d,r,R,rn,rr,atlas,core,target,atR,cofinal⟩:=
    paper_punctured_torus_round_end_chart s.modelTorus (j.symm.trans s.topologicalType)
  let top:=j.symm.trans s.topologicalType
  let _:=periodTorus_compactSpace s.modelTorus
  let _:=punctured_complex_curve_noncompact (0:PeriodTorus s.modelTorus)
  let _ : NoncompactSpace M:=⟨fun h=>noncompact_univ (PuncturedPeriodTorus s.modelTorus) (by simpa only [image_univ,top.surjective.range_eq] using h.image top.continuous)⟩
  have rp:0<r:=rn.lt_of_ne (by
    intro eq
    subst r
    obtain ⟨E,hE⟩:=paper_zero_radius_round_collar_iff_conformal_puncture.mp ⟨d,R,rr,atlas,core,target,atR⟩
    exact no ⟨compactifiedEndAtlas E,compactifiedEndAtlas_isManifold E hE,compactifiedEnd_inclusion_contMDiff E⟩)
  exact ⟨d,r,R,rp,rr,atlas,core,target,atR,cofinal⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nonfillable_surface_has_finite_modulus_collar
