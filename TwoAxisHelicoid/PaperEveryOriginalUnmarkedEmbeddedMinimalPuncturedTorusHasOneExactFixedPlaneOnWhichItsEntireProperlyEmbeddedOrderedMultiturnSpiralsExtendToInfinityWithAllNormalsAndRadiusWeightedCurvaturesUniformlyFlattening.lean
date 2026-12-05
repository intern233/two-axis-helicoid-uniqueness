import TwoAxisHelicoid.PaperOnceTheOriginalPhysicalPlaneIsFixedEverySufficientlyFarScaleHasOneProperClosedEmbeddedOutwardMultiturnSpiralOnTheInfiniteAnnulusOfThatExactPlaneWithArbitrarilyThinPrescribedInnerMaterial
import TwoAxisHelicoid.PaperEveryOriginalUnmarkedEmbeddedMinimalPuncturedTorusHasOneFixedPlaneDirectionAtAllScalesAndItsEntireCentralPlaneIsPhysicallySampledInBothPositionAndNormal

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- One fixed plane shared by all true original spirals, on the original
embedded surface without symmetry or end hypotheses. -/
theorem every_unmarked_original_embedded_minimal_punctured_torus_has_one_exact_fixed_physical_plane_and_genuine_proper_closed_embedded_multiturn_spirals_extending_to_infinity_in_that_plane
    (s:PaperSurface):
    ∃(N:E3→E3)(m:E3),IsGeometricUnitNormalField s.image N ∧ ∃un:‖m‖=1,
      originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m ∧ ∀B≥1,
    let X:=coordinateToEuclidean ∘ s.position
    ∃η>0,∀ε∈Ioc (0:ℝ) η,∀ζ>0,∀S≥1,∃δ>0,∀a∈Ioo (0:ℝ) δ,
      let T:=Icc (0:ℝ) B
      let Y:=fun p:s.carrier=>a • X p
      let P:=concentrationPlaneProjection un
      let H:=fun p:s.carrier=>inner ℝ (Y p) m
      ∃F:C(Ici (1:ℝ) × T,s.carrier),IsClosedEmbedding F ∧ IsProperMap F ∧
        (∀(r:Ici (1:ℝ))(y:T),let p:=F (r,y)
          P (Y p)=r.val • orientationRay (y.val:OrientationCircle) ∧ |H p|≤8*ε*r.val ∧
          (r.val≤S→|H p|<ζ) ∧ p∈OriginalProjectionChartRegion (P ∘ Y) ∧
          surfaceCurvatureScale s.position p<ε*(a/r.val) ∧ (‖N (X p)-m‖<ε ∨ ‖N (X p)+m‖<ε)) ∧
        ((∀(r:Ici (1:ℝ))(y z:T),z.val=y.val+1→H (F (r,y))<H (F (r,z))) ∨
         (∀(r:Ici (1:ℝ))(y z:T),z.val=y.val+1→H (F (r,z))<H (F (r,y)))) ∧
        ∀τ>0,∃R:ℝ,∀(r:Ici (1:ℝ)),R<r.val→∀y:T,let p:=F (r,y)
          surfaceCurvatureScale s.position p<τ*(a/r.val) ∧ (‖N (X p)-m‖<τ ∨ ‖N (X p)+m‖<τ):=by
  obtain ⟨N,m,normal,un,fixed⟩:=every_original_embedded_minimal_punctured_torus_has_an_actual_geometric_unit_normal_and_a_fixed_central_plane_sampled_at_all_scales_in_position_and_normal s
  exact ⟨N,m,normal,un,fixed,fun B turn=>every_original_surface_with_a_fixed_physically_sampled_limit_plane_has_genuine_properly_embedded_ordered_multiturn_spirals_in_that_same_plane_all_the_way_to_infinity s normal un fixed B turn⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_unmarked_original_embedded_minimal_punctured_torus_has_one_exact_fixed_physical_plane_and_genuine_proper_closed_embedded_multiturn_spirals_extending_to_infinity_in_that_plane
