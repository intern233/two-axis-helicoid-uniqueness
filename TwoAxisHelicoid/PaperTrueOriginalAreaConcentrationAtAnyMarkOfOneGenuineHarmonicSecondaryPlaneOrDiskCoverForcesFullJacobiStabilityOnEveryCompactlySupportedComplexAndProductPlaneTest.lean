import TwoAxisHelicoid.PaperTheGenuineAreaConcentratingLeavesOfArbitrarilyRecenteredOriginalDilationsSatisfyTheFullCoefficientOneJacobiStabilityInequalityOnEveryRegularHarmonicConformalCoveringDisk
import TwoAxisHelicoid.PaperTrueAreaConcentrationPropagatesAlongEveryRegularContinuousSpatialTraceWhichFollowsTheGermsOfGenuineMovingOriginalDilationDisks
import TwoAxisHelicoid.PaperRawImageUnitNormal
import TwoAxisHelicoid.PlanarPositiveSupersolution
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
/-- On the whole plane or unit disk parameter, actual area concentration at
even one mark gives coefficient-one stability for all compactly supported
variations. The surface normal is obtained from the original punctured torus.
The same result is returned in the product coordinates of the radial metric test. -/
theorem RegularCenteredMaterialTrack.true_area_concentration_at_any_mark_of_a_canonical_harmonic_cover_gives_full_jacobi_stability_in_complex_and_product_coordinates
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(domain:Ω=univ ∨ Ω=ball (0:ℂ) 1)
    (track:RegularCenteredMaterialTrack q b l (coordinateToEuclidean ∘ F) Ω)
    (geom:∀z∈Ω,(∀j,HarmonicAt (fun w=>F w j) z) ∧ ConformalCoordinateDerivatives F z ∧ Injective (fderiv ℝ F z)):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    let M:=areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea ((Z i) ⁻¹' U)) (l:Filter ℕ)
    ∀z∈Ω,coordinateToEuclidean (F z)∈M →
      (∀φ:ℂ→ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆Ω →
        0≤∫ z,planeGradientSq φ z-jacobiPotentialDensity F z*(φ z)^2) ∧
      ∀v:ℝ×ℝ→ℝ,ContDiff ℝ ∞ v → HasCompactSupport v → tsupport (scalarComplexLift v)⊆Ω →
        0≤planarQuadraticEnergy (fun p=>jacobiPotentialDensity F (planeComplex p)) v := by
  intro Z M z iz conc
  obtain ⟨ν,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  have dom:IsOpen Ω ∧ IsPreconnected Ω ∧ (0:ℂ)∈Ω:=by
    rcases domain with eq|eq
    · rw [eq];exact ⟨isOpen_univ,isPreconnected_univ,mem_univ _⟩
    · rw [eq];exact ⟨isOpen_ball,(convex_ball _ _).isPreconnected,mem_ball_self zero_lt_one⟩
  let _:PreconnectedSpace Ω:=isPreconnected_iff_preconnectedSpace.mp dom.2.1
  let X:=coordinateToEuclidean ∘ F
  let A:=fun w:Ω=>X w
  have cc:Continuous A:=continuousOn_iff_continuous_domRestrict.mp (fun w iw=>(coordinateToEuclidean.continuous.continuousAt.comp (analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt ((geom w iw).1 j))).continuousAt).continuousWithinAt)
  have germs(w:Ω):∃Q:CenteredOriginalLimitDisk s q b l,∃v∈ball (0:ℂ) Q.radius,coordinateToEuclidean (Q.position v)=A w ∧ Filter.map A (𝓝 w)≤Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 v):=by
    obtain ⟨Q,v,iv,eq,h⟩:=track.germ w w.property
    refine ⟨Q,v,iv,eq,?_⟩
    rw [show A=X ∘ Subtype.val from rfl,←Filter.map_map]
    exact (Filter.map_mono (show Tendsto Subtype.val (𝓝 w) (𝓝 (w:ℂ)) from continuous_subtype_val.continuousAt)).trans h
  have all:range A⊆M:=genuine_original_area_concentration_propagates_along_any_continuous_preconnected_spatial_track_following_genuine_curvature_regular_centered_disk_germs finer bp normal A cc germs (fun w=>track.curvature w w.property) ⟨z,iz⟩ conc
  have root:X 0∈M:=all ⟨⟨0,dom.2.2⟩,rfl⟩
  have stable (φ:ℂ→ℝ)(sf:ContDiff ℝ ∞ φ)(cf:HasCompactSupport φ)(within:tsupport φ⊆Ω):0≤∫ w,planeGradientSq φ w-jacobiPotentialDensity F w*(φ w)^2:=by
    obtain ⟨r,R,rp,big,sub,room⟩:=canonical_compact_test_has_nested_radii domain cf within
    exact track.true_original_area_concentration_gives_the_full_coefficient_one_jacobi_inequality_on_every_harmonic_conformal_parameter_disk finer bp normal dom.1 geom root r rp R big room φ sf cf sub
  refine ⟨stable,?_⟩
  intro v sv cv supp
  rw [planarQuadraticEnergy_eq_complex_integral (W:=fun z=>jacobiPotentialDensity F z) sv]
  exact stable _ (sv.comp Complex.equivRealProdCLM.contDiff) (cv.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph) supp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.true_area_concentration_at_any_mark_of_a_canonical_harmonic_cover_gives_full_jacobi_stability_in_complex_and_product_coordinates
