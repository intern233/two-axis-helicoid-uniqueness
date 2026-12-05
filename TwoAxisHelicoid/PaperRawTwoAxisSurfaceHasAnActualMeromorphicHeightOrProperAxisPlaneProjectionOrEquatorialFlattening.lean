import TwoAxisHelicoid.PaperThePhysicalCutGivesARegularEquatorAndAxisCurvatureControlWithoutAnyEndAssumptions
import TwoAxisHelicoid.PaperOriginalTwoAxisHeightsAreMeromorphicInSomeDirectionOrOneCentralPlanePersistsOnEverySpatialScale
import TwoAxisHelicoid.PaperTheOriginalProjectionOntoThePlaneOfItsTwoActualLinesIsProperWheneverItsThirdAxisConesAreEmpty
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- Without an end input, an original normalized two-axis surface has a
genuine holomorphic puncture, and on that very puncture either a coordinate
height is meromorphic, or its projection onto the two-line plane is proper,
or there is a contained line with a regular flat blowdown equator at all
scales, and uniform curvature control off every cone around that line. -/
theorem an_actual_puncture_with_a_meromorphic_height_or_proper_projection_or_original_equatorial_flattening
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){T:ChartedSpace ℂ s.image}(hT:IsComplexStructureOf s.image N T):
    letI:=T
    ∃E:PuncturedComplexEnd s.image,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image ∧
    let Y:=(fun x:s.image=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
    let X:=coordinateToEuclidean ∘ s.position
    (∃k:Fin 3,MeromorphicAt (fun z=>immersionComplexCoefficient Y z k) 0) ∨
    IsProperMap (physicalTwoAxisPlaneProjection s) ∨
    ∃m:E3,(m=e1 ∨ m=e3) ∧ HasRegularCentralBlowdownEquator s m ∧
    (∀η:ℝ,0<η → ∃δ>0,∃B>0,∀q:s.carrier,B≤‖X q‖ → |inner ℝ (‖X q‖⁻¹ • X q) m|<δ →
       ‖X q‖*surfaceCurvatureScale s.position q<η ∧ (‖N (X q)-m‖<η ∨ ‖N (X q)+m‖<η)) ∧
    ∀ε:ℝ,0<ε → ∃C>0,∃R>0,∀q:s.carrier,R≤‖X q‖ → ε*‖X q‖≤‖X q-inner ℝ (X q) m • m‖ →
          ‖X q‖*surfaceCurvatureScale s.position q≤C:=by
  let _:=T
  have fill:=every_actual_two_axis_punctured_torus_has_a_conformal_one_point_filling_for_its_given_induced_complex_structure s rfl normal hT horizontal vertical
  obtain ⟨E,he⟩:=a_holomorphic_one_point_filling_of_an_original_induced_structure_yields_an_actual_holomorphic_punctured_disk_coordinate ⟨s,rfl⟩ hT fill
  refine ⟨E,he,?_⟩
  rcases a_meromorphic_cartesian_height_or_one_single_central_plane_in_every_actual_blowdown s normal hT horizontal vertical E he with mer|⟨k,_,all⟩
  · exact Or.inl mer
  right
  let m:E3:=EuclideanSpace.single k 1
  by_cases perp:k=1
  · left
    apply a_persistent_flat_third_axis_normal_forces_the_original_two_axis_projection_to_be_proper s horizontal vertical
    intro a l finer sh S L A blow reg hits out
    have eq:m=e2:=by subst k;apply PiLp.ext;intro i;fin_cases i <;> simp [m,e2,coordinateToEuclidean]
    exact ⟨0,eq ▸ (show IsFlatBlowdownPlane A m 0 from (all finer sh A blow reg hits out).1)⟩
  right
  have axis:m=e1 ∨ m=e3:=by
    fin_cases k
    · left;apply PiLp.ext;intro i;fin_cases i <;> simp [m,e1,coordinateToEuclidean]
    · exact (perp rfl).elim
    · right;apply PiLp.ext;intro i;fin_cases i <;> simp [m,e3,coordinateToEuclidean]
  exact ⟨m,axis,true_axial_central_planes_on_all_scales_control_the_original_normals_and_the_curvature_off_their_contained_axis s normal hT horizontal vertical axis
    (by intro a l finer sh S L A blow reg hits out;exact (all finer sh A blow reg hits out).1)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_puncture_with_a_meromorphic_height_or_proper_projection_or_original_equatorial_flattening
