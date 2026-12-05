import TwoAxisHelicoid.PaperTwoActualStraightAxesSupplyTheOriginalPunctureAndTheFullRhombicMarkingWithoutEndAssumptions
import TwoAxisHelicoid.PaperGivenRhombicCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric Matrix
open scoped Topology ContDiff Manifold
/-- The true parametrization of the original, normalized two-axis surface
is a periodic harmonic conformal immersion on a punctured rhombic torus.
The compact marking and the physical position refer to the same surface. -/
theorem every_actual_original_two_axis_surface_has_its_own_harmonic_conformal_rhombic_cover
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∃E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
    letI:=compactifiedEndAtlas E
    ∃(t:ℝ)(ht:0<t)(J:OnePoint M≃ₜPeriodTorus (rhombicPeriodPair t ht)),
      J OnePoint.infty=0 ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm ∧
      TwoAxisHarmonicConformalImmersion (rhombicPeriodPair t ht) (paperMarkedCover J):=by
  let _:=S
  obtain ⟨E,he,t,ht,J,f,g,mf,mg,jh,ji,jz,rf,rg⟩:=
    every_original_surface_containing_the_two_standard_lines_has_a_genuine_holomorphic_puncture_and_biholomorphic_rhombic_marking
      hm normal hS ax az
  exact ⟨E,he,t,ht,J,jz,jh,ji,paper_given_rhombic_cover_immersion hm hS normal.continuous normal.unit
    E he ht J jz jh ji f g mf mg rf rg⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_original_two_axis_surface_has_its_own_harmonic_conformal_rhombic_cover
