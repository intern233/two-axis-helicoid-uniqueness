import TwoAxisHelicoid.PaperAUniformlySampledVerticalCentralPlaneGivesTheActualDoublePoleModelAndTheOriginalAsymptoticHelicoid
import TwoAxisHelicoid.PaperTheCommonSampledNormalOfTheOriginalSurfaceTransportsThroughTheActualAxisExchange
import TwoAxisHelicoid.PaperActualTwoAxisSurfacesHaveAMeromorphicCartesianHeightOrAProperProjectionToTheirAxisPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- In the normalized two-line frame, either the original surface has a
genuine helicoidal asymptote or its unique sampled normal is the common
perpendicular of the two lines. Both possible contained axes give genuine
compact double-pole models in the corresponding vertical frame. -/
theorem two_actual_axes_force_an_asymptotic_helicoid_or_the_persistent_perpendicular_direction
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    (∃H,IsHelicoid H ∧ DistTendsToZero s.image H) ∨
    (originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position)
      (N ∘ coordinateToEuclidean ∘ s.position) e2 ∧ IsProperMap (physicalTwoAxisPlaneProjection s)):=by
  obtain ⟨k,lim,all⟩:=every_original_two_axis_surface_has_one_central_coordinate_plane_common_to_all_its_physical_blowdowns s normal horizontal vertical
  fin_cases k
  · left
    let t:=s.transport exchangeAxisFrame
    have east:EuclideanSpace.single (0:Fin 3) (1:ℝ)=e1:=by
      apply PiLp.ext; intro i; fin_cases i <;> simp [e1,coordinateToEuclidean]
    have swap:exchangeAxisIsometry e1=e3:=by
      apply PiLp.ext;intro i;fin_cases i <;> simp [exchangeAxisIsometry,e1,e3,axisExchangeLinear,axisExchangeCoordinates,coordinateToEuclidean]
    have hx(z:ℝ):(![z,0,0]:Fin 3→ℝ)∈range t.position:=by
      obtain ⟨p,hp⟩:=vertical z
      refine ⟨p,?_⟩
      change (s.transport exchangeAxisFrame).position p=_
      rw [exchangeAxis_position,hp]
      ext i;fin_cases i <;> simp [axisExchangeLinear,axisExchangeCoordinates]
    have hz(z:ℝ):(![0,0,z]:Fin 3→ℝ)∈range t.position:=by
      obtain ⟨p,hp⟩:=horizontal z
      refine ⟨p,?_⟩
      change (s.transport exchangeAxisFrame).position p=_
      rw [exchangeAxis_position,hp]
      ext i;fin_cases i <;> simp [axisExchangeLinear,axisExchangeCoordinates]
    obtain ⟨N',normal'⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus t.image from ⟨t,rfl⟩)
    change originalPlaneNormalLimitAtAllScales _ _ (EuclideanSpace.single (0:Fin 3) (1:ℝ)) at lim
    rw [east] at lim
    have transported:=the_axis_exchange_preserves_all_original_plane_normal_approximations s normal normal' lim
    obtain ⟨model⟩:=the_two_original_axes_and_vertical_normal_samples_force_the_actual_compact_double_pole_model t hx hz normal' (swap ▸ transported)
    exact a_true_helicoidal_distance_asymptote_descends_through_any_rigid_frame s exchangeAxisFrame (t.asymptotic_helicoid_of_compactDoublePoles model)
  · right
    have north:EuclideanSpace.single (1:Fin 3) (1:ℝ)=e2:=by
      apply PiLp.ext;intro i;fin_cases i <;> simp [e2,coordinateToEuclidean]
    refine ⟨north ▸ lim,a_persistent_flat_third_axis_normal_forces_the_original_two_axis_projection_to_be_proper s horizontal vertical ?_⟩
    intro a l finer shr S L A blow reg hits out
    exact ⟨0,north ▸ (all finer shr A blow reg hits out).1⟩
  · left
    have up:EuclideanSpace.single (2:Fin 3) (1:ℝ)=e3:=by
      apply PiLp.ext;intro i;fin_cases i <;> simp [e3,coordinateToEuclidean]
    obtain ⟨model⟩:=the_two_original_axes_and_vertical_normal_samples_force_the_actual_compact_double_pole_model s horizontal vertical normal (up ▸ lim)
    exact s.asymptotic_helicoid_of_compactDoublePoles model
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_actual_axes_force_an_asymptotic_helicoid_or_the_persistent_perpendicular_direction
