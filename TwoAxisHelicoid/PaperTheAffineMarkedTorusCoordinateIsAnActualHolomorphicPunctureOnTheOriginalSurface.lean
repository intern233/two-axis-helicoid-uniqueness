import TwoAxisHelicoid.PaperTwoActualStraightAxesSupplyTheOriginalPunctureAndTheFullRhombicMarkingWithoutEndAssumptions
import TwoAxisHelicoid.CompactPointPuncturedEnd
import TwoAxisHelicoid.MarkedPuncturedUniformization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Function
open scoped Topology OnePoint Manifold ContDiff
/-- The actual affine lattice parameter at zero is a maximal-atlas end
chart on the original marked surface, with explicit projection everywhere
on its finite source. -/
theorem the_finite_surface_has_a_holomorphic_puncture_in_the_very_affine_coordinate_of_its_pointed_marking
    {M:Type*}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M][IsManifold 𝓘(ℂ,ℂ) ω M]
    (b:M)(E:PuncturedComplexEnd M)(hE:E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    {L:PeriodPair}(J:OnePoint M≃ₜPeriodTorus L)(zero:J OnePoint.infty=0):
    letI:=compactifiedEndAtlas E
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm →
    ∃D:PuncturedComplexEnd M,D.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      ∀p∈D.coord.source,periodTorusProjection L (D.coord p)=J (p:OnePoint M):=by
  let _:=compactifiedEndAtlas E
  let _:=compactifiedEndAtlas_isManifold E hE
  intro hol inv
  obtain ⟨d,ds,pr⟩:=periodTorusProjection_isLocalHomeomorph L 0
  have dz:d 0=0:=by rw [←pr];exact (periodTorusProjection_eq_zero L 0).mpr L.lattice.zero_mem
  have atlas:d.symm∈atlas ℂ (PeriodTorus L):=pr.symm
  let χ:=J.toOpenPartialHomeomorph.trans d.symm
  have hχ:=biholomorphic_chart_pullback J hol inv d.symm (IsManifold.subset_maximalAtlas atlas)
  have hp:OnePoint.infty∈χ.source:=⟨mem_univ _,by change J OnePoint.infty∈d.target;rw [zero,←dz];exact d.map_source ds⟩
  have zχ:χ OnePoint.infty=0:=by change d.symm (J OnePoint.infty)=0;rw [zero,←dz,d.left_inv ds]
  obtain ⟨D,he,hs,hi⟩:=compact_point_chart_gives_punctured_end b χ hp zχ
  refine ⟨D,?_,?_⟩
  · apply D.coord.mem_maximalAtlas_of_contMDiffOn
    · intro p h
      have forward:=(contMDiffAt_of_mem_maximalAtlas hχ (hs p h)).comp p (compactifiedEnd_inclusion_contMDiff E p)
      exact (forward.congr_of_eventuallyEq (Eventually.of_forall he)).contMDiffWithinAt
    · intro w hw
      have hwt:w∈χ.target:=by
        have h:=χ.map_source (hs _ (D.coord.map_target hw))
        rwa [←he,D.coord.right_inv hw] at h
      have a:=((hi w hw) ▸ compactifiedEnd_finite_inverse_contMDiffAt E b (D.coord.symm w)).comp w
        (contMDiffAt_symm_of_mem_maximalAtlas hχ hwt)
      apply ContMDiffAt.contMDiffWithinAt
      apply a.congr_of_eventuallyEq
      filter_upwards [D.coord.open_target.mem_nhds hw] with z hz
      exact congrArg (fun q:OnePoint M=>q.elim b id) (hi z hz)
  · intro p hx
    rw [he p,pr]
    exact d.right_inv (hs p hx).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_finite_surface_has_a_holomorphic_puncture_in_the_very_affine_coordinate_of_its_pointed_marking
