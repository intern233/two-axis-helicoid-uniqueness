import TwoAxisHelicoid.PaperEveryHolomorphicOnePointFillingOfTheActualSurfaceSuppliesAGenuineHolomorphicPuncturedDiskChart
import TwoAxisHelicoid.PaperEveryOriginalTwoAxisSurfaceHasAnUnconditionallyFillableInducedConformalEnd
import TwoAxisHelicoid.PaperActualRhombicExistence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology ContDiff Manifold
/-- For both real coordinate lines, the compact rhombic marking and its
two antiholomorphic reflections are obtained from the original induced
geometry, including the existence of its analytic punctured disk. -/
theorem every_original_surface_containing_the_two_standard_lines_has_a_genuine_holomorphic_puncture_and_biholomorphic_rhombic_marking
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∃E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
    letI:=compactifiedEndAtlas E
    ∃ (t : ℝ) (ht : 0<t) (J : OnePoint M ≃ₜ PeriodTorus (rhombicPeriodPair t ht))
      (f g : M ≃ₜ M),
      (∀ x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3))) ∧
      (∀ x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3))) ∧
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm ∧
      J OnePoint.infty=0 ∧
      (∀ x,J (f.onePointCongr x)=rhombicHorizontalReflection ht (J x)) ∧
      (∀ x,J (g.onePointCongr x)=rhombicVerticalReflection ht (J x)):=by
  let _:=S
  obtain ⟨s,hs⟩:=hm
  have coords(v:Fin 3→ℝ)(mem:coordinateToEuclidean v∈M):v∈range s.position:=by
    rw [←hs] at mem
    obtain ⟨q,hq⟩:=mem
    exact ⟨q,congrArg WithLp.ofLp hq⟩
  have filled:=every_actual_two_axis_punctured_torus_has_a_conformal_one_point_filling_for_its_given_induced_complex_structure
    s hs normal hS (fun t=>coords _ (ax ⟨t,rfl⟩)) (fun t=>coords _ (az ⟨t,rfl⟩))
  obtain ⟨E,he⟩:=a_holomorphic_one_point_filling_of_an_original_induced_structure_yields_an_actual_holomorphic_punctured_disk_coordinate ⟨s,hs⟩ hS filled
  exact ⟨E,he,paper_actual_rhombic_marking_exists ⟨s,hs⟩ hS normal.continuous normal.unit ax az E he⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_surface_containing_the_two_standard_lines_has_a_genuine_holomorphic_puncture_and_biholomorphic_rhombic_marking
