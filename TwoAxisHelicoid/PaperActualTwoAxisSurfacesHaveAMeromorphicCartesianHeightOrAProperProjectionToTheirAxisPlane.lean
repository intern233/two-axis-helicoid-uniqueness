import TwoAxisHelicoid.PaperAPersistentCentralPlaneNormalToEitherContainedAxisForcesAGenuineHeightPoleInEveryOriginalPuncture
import TwoAxisHelicoid.PaperTheOriginalProjectionOntoThePlaneOfItsTwoActualLinesIsProperWheneverItsThirdAxisConesAreEmpty
import TwoAxisHelicoid.PaperOriginalTwoAxisHeightsAreMeromorphicInSomeDirectionOrOneCentralPlanePersistsOnEverySpatialScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- An embedded minimal punctured torus with both normalized axes
has an actual holomorphic puncture on which some Cartesian height
differential is meromorphic, or its projection onto the plane spanned
by its two lines is proper. No directional end hypothesis is used. -/
theorem every_actual_two_axis_punctured_torus_has_a_meromorphic_cartesian_height_or_a_proper_projection_to_the_plane_of_its_lines
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){T:ChartedSpace ℂ s.image}(hT:IsComplexStructureOf s.image N T):
    letI:=T
    ∃E:PuncturedComplexEnd s.image,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image ∧
    let Y:=(fun x:s.image=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
    (∃k:Fin 3,MeromorphicAt (fun z=>immersionComplexCoefficient Y z k) 0) ∨
    IsProperMap (physicalTwoAxisPlaneProjection s):=by
  let _:=T
  have fill:=every_actual_two_axis_punctured_torus_has_a_conformal_one_point_filling_for_its_given_induced_complex_structure s rfl normal hT horizontal vertical
  obtain ⟨E,he⟩:=a_holomorphic_one_point_filling_of_an_original_induced_structure_yields_an_actual_holomorphic_punctured_disk_coordinate ⟨s,rfl⟩ hT fill
  refine ⟨E,he,?_⟩
  rcases a_meromorphic_cartesian_height_or_one_single_central_plane_in_every_actual_blowdown s normal hT horizontal vertical E he with mer|⟨k,_,all⟩
  · exact Or.inl mer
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
  obtain ⟨j,_,atEnd⟩:=a_persistent_central_plane_perpendicular_to_a_contained_straight_axis_forces_a_genuine_height_pole_at_the_original_puncture s rfl normal hT horizontal vertical axis (by
    intro a sh l finer S L A org blow reg hits out
    exact (all finer sh A blow reg hits out).1)
  obtain ⟨_,_,_,_,_,_,mer,_⟩:=atEnd E he
  exact ⟨j,mer⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_two_axis_punctured_torus_has_a_meromorphic_cartesian_height_or_a_proper_projection_to_the_plane_of_its_lines
