import TwoAxisHelicoid.PaperTrueOriginalAreaConcentrationAtAnyMarkOfOneGenuineHarmonicSecondaryPlaneOrDiskCoverForcesFullJacobiStabilityOnEveryCompactlySupportedComplexAndProductPlaneTest
import TwoAxisHelicoid.PaperEveryImmersedRegularSecondaryParameterHasPreciselyTheSameSpatialGermAsEachActualCenteredDiskThroughThatPointAndContainsItsEntireLocalImage
import TwoAxisHelicoid.PaperOutsideTrueAreaConcentrationTheEntireMaterialTraceOfAnyCurvatureRegularCenteredOriginalZoomGenuinelyEqualsTheSingleSpatialAnalyticDiskGermAtItsMark
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Function Filter Metric Topology Manifold Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
/-- A negative-test cover can wind repeatedly around its leaf, yet the entire
spatial image near a mark is a single actual embedded disk germ. -/
theorem RegularCenteredMaterialTrack.at_each_mark_of_a_negative_test_cover_the_entire_spatial_image_has_exactly_the_germ_of_each_actual_disk
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(domain:Ω=univ ∨ Ω=ball (0:ℂ) 1)
    (track:RegularCenteredMaterialTrack q b l (coordinateToEuclidean ∘ F) Ω)
    (geom:∀z∈Ω,(∀j,HarmonicAt (fun w=>F w j) z) ∧ ConformalCoordinateDerivatives F z ∧ Injective (fderiv ℝ F z))
    (trial:∃φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆Ω ∧
      (∫z,planeGradientSq φ z-jacobiPotentialDensity F z*(φ z)^2)<0):
    let _Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    let X:=coordinateToEuclidean ∘ F
    let U:=X '' Ω
    ∀x∈U,∀Q:CenteredOriginalLimitDisk s q b l,∀u∈ball 0 Q.radius,coordinateToEuclidean (Q.position u)=x →
      𝓝[U] x=Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 u) := by
  intro Z X U x hx Q u iu eq
  obtain ⟨z,iz,atZ⟩:=hx
  let L:=materialSetTrace l (fun i=>range (Z i))
  have sub:U⊆L:=by
    rintro y ⟨j,ij,rfl⟩
    obtain ⟨D,v,iv,atV,_⟩:=track.germ j ij
    change coordinateToEuclidean (D.position v)=X j at atV
    rw [←atV]
    exact materialSetTrace_contains_marked_limit (z:=fun i=>Z i (D.parameter i v)) (Eventually.of_forall fun i=>mem_range_self _) (coordinateToEuclidean.continuous.continuousAt.tendsto.comp (D.values.tendsto_at iv))
  have no:coordinateToEuclidean (F z)∉areaConcentrationSet (fun i V=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea ((Z i) ⁻¹' V)) (l:Filter ℕ):=by
    intro bad
    obtain ⟨φ,sf,cp,ip,neg⟩:=trial
    exact neg.not_ge ((track.true_area_concentration_at_any_mark_of_a_canonical_harmonic_cover_gives_full_jacobi_stability_in_complex_and_product_coordinates finer bp domain geom z iz bad).1 φ sf cp ip)
  have source:=track.curvature z iz
  change coordinateToEuclidean (F z)=x at atZ
  rw [atZ,←eq] at no
  have src:coordinateToEuclidean (Q.position u)=X z:=eq.trans atZ.symm
  have localG:=Q.at_a_curvature_regular_point_outside_actual_area_concentration_the_whole_material_spatial_trace_has_exactly_its_analytic_disk_germ finer bp normal iu (by simp only [Function.comp_apply];rw [src];exact source) no
  have same:Q.position u=F z:=surfaceCartesianEquiv.symm.injective src
  have ref:=track.every_actual_disk_through_a_regular_immersed_parameter_point_has_exactly_its_parameter_image_germ bp iz
    (analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt ((geom z iz).1 j))).contDiffAt (geom z iz).2.2 Q iu same
  have gr:Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 u)=Filter.map X (𝓝 z):=by rw [←Filter.map_map,ref,Filter.map_map]
  apply le_antisymm
  · change 𝓝[L] (coordinateToEuclidean (Q.position u))=_ at localG
    rw [←localG,eq]
    exact nhdsWithin_mono x sub
  · rw [gr]
    apply tendsto_nhdsWithin_iff.mpr
    have op:IsOpen Ω:=by rcases domain with eq|eq;exact eq ▸ isOpen_univ;exact eq ▸ isOpen_ball
    refine ⟨?_,mem_of_superset (op.mem_nhds iz) (fun j ij=>⟨j,ij,rfl⟩)⟩
    rw [←atZ]
    exact coordinateToEuclidean.continuous.continuousAt.tendsto.comp (analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt ((geom z iz).1 j))).continuousAt
/-- A locally uniform material limit on the spatial trace is continuous
in the ambient subspace topology. -/
theorem a_signed_normal_uniformly_approached_by_all_original_material_marks_at_each_trace_point_is_spatially_continuous
    {ι V:Type*}{l:Filter ι}[l.NeBot](Z:ι→V→E3)(A:V→E3)(U:Set E3)(N:E3→E3)
    (existsMark:∀x∈U,∃v:ι→V,Tendsto (fun i=>Z i (v i)) l (𝓝 x))
    (all:∀x∈U,∀ε>0,∃d>0,∀ᶠ i in l,∀v:V,dist (Z i v) x<d → dist (A v) (N x)<ε):
    ContinuousOn N U := by
  intro x hx
  apply Metric.continuousWithinAt_iff.mpr
  intro ε ep
  obtain ⟨d,dp,near⟩:=all x hx (ε/2) (half_pos ep)
  refine ⟨d/2,half_pos dp,?_⟩
  intro y hy close
  obtain ⟨v,lim⟩:=existsMark y hy
  obtain ⟨e,ee,yn⟩:=all y hy (ε/2) (half_pos ep)
  obtain ⟨i,here,there,pos⟩:=(near.and (yn.and (Metric.tendsto_nhds.mp lim (min (d/2) e) (lt_min (half_pos dp) ee)))).exists
  have nx:dist (Z i (v i)) x<d:=(dist_triangle _ y _).trans_lt (by linarith only [pos.trans_le (min_le_left _ _),close])
  have ny:=there (v i) (pos.trans_le (min_le_right _ _))
  have xx:=here (v i) nx
  exact (dist_triangle _ (A (v i)) _).trans_lt (by rw [dist_comm (N y)];linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.at_each_mark_of_a_negative_test_cover_the_entire_spatial_image_has_exactly_the_germ_of_each_actual_disk
#print axioms TwoAxisHelicoid.Paper.a_signed_normal_uniformly_approached_by_all_original_material_marks_at_each_trace_point_is_spatially_continuous
