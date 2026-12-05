import TwoAxisHelicoid.PaperAPersistentCentralPlaneNormalToEitherContainedAxisForcesAGenuineHeightPoleInEveryOriginalPuncture
import TwoAxisHelicoid.PaperTheOriginalProjectionOntoThePlaneOfItsTwoActualLinesIsProperWheneverItsThirdAxisConesAreEmpty
import TwoAxisHelicoid.PaperOriginalTwoAxisHeightsAreMeromorphicInSomeDirectionOrOneCentralPlanePersistsOnEverySpatialScale
import TwoAxisHelicoid.PaperAllOriginalTwoAxisBlowdownsHaveTheSameCentralCoordinatePlaneWithoutAnyEndHypotheses
import TwoAxisHelicoid.PaperAPersistentCentralPlaneNormalToATrueContainedAxisForcesTheExactPhysicalHeightDoublePoleInEveryActualComplexPuncture
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- The same contained axis works in every actual conformal puncture chart.
The remaining alternative is the genuine proper projection to the plane
spanned by the two lines. -/
theorem every_original_two_axis_surface_has_a_contained_axis_with_exact_double_height_pole_or_a_proper_axis_plane_projection
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){T:ChartedSpace ℂ s.image}(hT:IsComplexStructureOf s.image N T):
    (∃m:E3,(m=e1 ∨ m=e3) ∧
    ∃k:Fin 3,((m=e1 ∧ k=0) ∨ (m=e3 ∧ k=2)) ∧
    letI:=T
    ∀(E:PuncturedComplexEnd s.image), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image→
    let Y:=(fun p:s.image=>WithLp.ofLp (p:E3)) ∘ E.coord.symm
    ∃F:ℂ→ℂ,MeromorphicAt F 0 ∧ meromorphicOrderAt F 0=((-1:ℤ):WithTop ℤ) ∧
      (∀ᶠ z in 𝓝[≠] (0:ℂ),(F z).re=(E.coord.symm z:E3) k ∧ HasDerivAt F (immersionComplexCoefficient Y z k) z) ∧
      MeromorphicAt (fun z=>immersionComplexCoefficient Y z k) 0 ∧
      meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z k) 0=((-2:ℤ):WithTop ℤ)) ∨ IsProperMap (physicalTwoAxisPlaneProjection s):=by
  obtain ⟨k,_,all⟩:=every_original_two_axis_surface_has_one_central_coordinate_plane_common_to_all_its_physical_blowdowns s normal horizontal vertical
  let m:E3:=EuclideanSpace.single k 1
  by_cases perp:k=1
  · right
    apply a_persistent_flat_third_axis_normal_forces_the_original_two_axis_projection_to_be_proper s horizontal vertical
    intro a l finer sh S L A blow reg hits out
    have eq:m=e2:=by subst k;apply PiLp.ext;intro i;fin_cases i <;> simp [m,e2,coordinateToEuclidean]
    exact ⟨0,eq ▸ (show IsFlatBlowdownPlane A m 0 from (all finer sh A blow reg hits out).1)⟩
  left
  have axis:m=e1 ∨ m=e3:=by
    fin_cases k
    · left;apply PiLp.ext;intro i;fin_cases i <;> simp [m,e1,coordinateToEuclidean]
    · exact (perp rfl).elim
    · right;apply PiLp.ext;intro i;fin_cases i <;> simp [m,e3,coordinateToEuclidean]
  exact ⟨m,axis,a_persistent_central_plane_perpendicular_to_a_true_axis_forces_a_simple_physical_height_and_exactly_double_height_differential_pole s rfl normal hT horizontal vertical axis (by
    intro a sh l finer S L A org blow reg hits out
    exact (all finer sh A blow reg hits out).1)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_two_axis_surface_has_a_contained_axis_with_exact_double_height_pole_or_a_proper_axis_plane_projection
