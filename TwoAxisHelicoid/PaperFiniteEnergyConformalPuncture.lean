import TwoAxisHelicoid.PaperExhaustionAnnularEnergy
import TwoAxisHelicoid.ComplexEndCompactification
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory Complex
open scoped ContDiff Manifold OnePoint

theorem conformal_puncture_of_finite_dirichlet_exhaustion
    {M:Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (L:PeriodPair) (top:M≃ₜPuncturedPeriodTorus L) (f:M→ℝ)
    (esc:Tendsto f (cocompact M) atTop)
    (dirichlet:∀d:OpenPartialHomeomorph M ℂ,d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→IsCompact d.sourceᶜ→
      ∃K:Set M,IsCompact K ∧ (∀z∈d.target,d.symm z∉K→DifferentiableAt ℝ (f ∘ d.symm) z) ∧
        IntegrableOn (fun z=>‖fderiv ℝ (f ∘ d.symm) z‖^2) {z:ℂ|z∈d.target ∧ d.symm z∉K}):
    ∃E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M:=by
  let _:=periodTorus_compactSpace L
  let _:=punctured_complex_curve_noncompact (0:PeriodTorus L)
  let _:NoncompactSpace M:=⟨fun h=>noncompact_univ (PuncturedPeriodTorus L) (by
    simpa only [image_univ,top.surjective.range_eq] using h.image top.continuous)⟩
  obtain ⟨d,r,R,r0,rr,an,core,target,lim,far⟩:=paper_punctured_torus_round_end_chart L top
  obtain ⟨K,ck,df,fin⟩:=dirichlet d an core
  obtain ⟨t,rt,avoids⟩:=far K ck
  let s:=min R t
  have rs:r<s:=lt_min rr rt
  have inside{z:ℂ}(lo:r<‖z‖)(hi:‖z‖<s):z∈d.target ∧ d.symm z∉K:=
    ⟨target ▸ ⟨lo,hi.trans_le (min_le_left _ _)⟩,avoids z lo (hi.trans_le (min_le_right _ _))⟩
  have rz:r=0:=by
    apply inner_radius_zero_of_finite_dirichlet_exhaustion r0 rs (f ∘ d.symm)
    · intro z zl zh;exact df z (inside zl zh).1 (inside zl zh).2
    · exact fin.mono_set fun z hz=>inside hz.1 hz.2
    · intro B
      obtain ⟨C,cc,cb⟩:=mem_cocompact.mp (esc.eventually_gt_atTop B)
      obtain ⟨u,ru,ua⟩:=far C cc
      exact ⟨u,ru,fun z zl zh=>cb (ua z zl zh)⟩
  subst r
  exact paper_zero_radius_round_collar_iff_conformal_puncture.mp ⟨d,R,rr,an,core,target,lim⟩

theorem raw_induced_compactification_of_finite_dirichlet_exhaustion
    {M:Set E3} (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (f:M→ℝ) (esc:Tendsto f (cocompact M) atTop)
    (dirichlet:letI:=S
      ∀d:OpenPartialHomeomorph M ℂ,d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→IsCompact d.sourceᶜ→
        ∃K:Set M,IsCompact K ∧ (∀z∈d.target,d.symm z∉K→DifferentiableAt ℝ (f ∘ d.symm) z) ∧
          IntegrableOn (fun z=>‖fderiv ℝ (f ∘ d.symm) z‖^2) {z:ℂ|z∈d.target ∧ d.symm z∉K}):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _:=S
  let _:=hS.1
  obtain ⟨s,hs⟩:=hM
  have emb:IsEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier≃ₜM:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  obtain ⟨E,hE⟩:=conformal_puncture_of_finite_dirichlet_exhaustion s.modelTorus (j.symm.trans s.topologicalType) f esc dirichlet
  exact ⟨compactifiedEndAtlas E,compactifiedEndAtlas_isManifold E hE,compactifiedEnd_inclusion_contMDiff E⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_induced_compactification_of_finite_dirichlet_exhaustion
