import TwoAxisHelicoid.PaperEveryOriginalEndConjugateHasOneSingleValuedSpatialLimitOnTheWholeImageOfEachGenuineNegativeSecondaryCoverIndependentOfAllOriginalMaterialMarks
import TwoAxisHelicoid.PaperTheActualOrientedOriginalGaussNormalsAtEveryMarkOfANegativeSecondaryCoverHaveOneGenuineUniformSignedLimitIndependentOfAllOriginalApproachingPoints
import TwoAxisHelicoid.PaperTheSingleValuedLimitOfAnActualGloballyDefinedEndConjugateOnAnyRegularMovingSecondaryDiskHasExactlyThePhysicalConormalAsItsDerivative
import TwoAxisHelicoid.PaperEveryImmersedRegularSecondaryParameterHasPreciselyTheSameSpatialGermAsEachActualCenteredDiskThroughThatPointAndContainsItsEntireLocalImage
import TwoAxisHelicoid.PaperTheTruePhysicalEndCompanionHasTheSameAmbientGeometricUnitNormalOnTheEntireOriginalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Function Filter Metric Topology Manifold Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
/-- The single original sheet on a negative-test cover gives a spatial, globally
single-valued conjugate on its entire physical image. Its derivative on
each genuine centered disk is the conormal with the signed material normal. -/
theorem RegularCenteredMaterialTrack.every_negative_test_leaf_of_a_true_remote_secondary_zoom_has_a_global_physical_primitive_of_its_actual_oriented_conormal
    {s:PaperSurface}{q:ℕ→s.carrier}{a t:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(ap:∀i,0<a i)(tp:∀i,0<t i)
    (az:Tendsto a (l:Filter ℕ) (𝓝 0))(tz:Tendsto t (l:Filter ℕ) (𝓝 0)){w:E3}(nz:w≠0)
    (ow:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 w))
    {F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(domain:Ω=univ ∨ Ω=ball (0:ℂ) 1)
    (track:RegularCenteredMaterialTrack q (fun i=>a i/t i) l (coordinateToEuclidean ∘ F) Ω)
    (geom:∀z∈Ω,(∀j,HarmonicAt (fun w=>F w j) z) ∧ ConformalCoordinateDerivatives F z ∧ Injective (fderiv ℝ F z))
    (trial:∃φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆Ω ∧
      (∫z,planeGradientSq φ z-jacobiPotentialDensity F z*(φ z)^2)<0)
    :
    let U:=(coordinateToEuclidean ∘ F) '' Ω
    let b:=fun i=>a i/t i
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    ∃(G:E3→RawSpatialCoordinates)(N:E3→E3)(ν:E3→E3),IsGeometricUnitNormalField s.image ν ∧
      ContinuousOn G U ∧ ∀x∈U,‖N x‖=1 ∧
        (∀ε>0,∃d>0,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) x<d →
          dist (ν (coordinateToEuclidean (s.position v))) (N x)<ε) ∧
        ∀Q:CenteredOriginalLimitDisk s q b l,∀u∈ball 0 Q.radius,coordinateToEuclidean (Q.position u)=x →
          HasFDerivAt (fun j=>G (coordinateToEuclidean (Q.position j)))
            (-((rawCrossContinuous (surfaceCartesianEquiv (N x))).comp (fderiv ℝ Q.position u))) u := by
  classical
  intro U b Z
  obtain ⟨K,C,ν,ck,normal,companion⟩:=an_arbitrary_original_surface_has_an_actual_end_conjugate_with_a_single_ambient_geometric_normal_for_all_material_parameters s
  let R:=fun v:s.carrier=>surfaceCartesianEquiv (ν (coordinateToEuclidean (s.position v)))
  have bp (i):0<b i:=div_pos (ap i) (tp i)
  have op:IsOpen Ω:=by rcases domain with eq|eq;exact eq ▸ isOpen_univ;exact eq ▸ isOpen_ball
  have oz:(0:ℂ)∈Ω:=by rcases domain with eq|eq;simp [eq];simp [eq]
  let root:U:=⟨(coordinateToEuclidean ∘ F) 0,⟨0,oz,rfl⟩⟩
  obtain ⟨v,g,_,_,glim,_,cg⟩:=track.every_actual_original_end_conjugate_has_a_single_mark_independent_normalized_spatial_limit_on_the_entire_image_of_a_remote_negative_test_cover finer ap tp az tz nz ow normal domain geom trial K ck C R companion root
  let G:=fun x:E3=>if hx:x∈U then surfaceCartesianEquiv (g ⟨x,hx⟩) else 0
  have normals (x:E3)(hx:x∈U):∃n:E3,‖n‖=1 ∧ ∀ε>0,∃d>0,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,
      dist (Z i v) x<d → dist (ν (coordinateToEuclidean (s.position v))) n<ε:=by
    obtain ⟨z,iz,rfl⟩:=hx
    exact track.the_oriented_original_normal_has_a_uniform_signed_spatial_limit_at_every_mark_of_a_negative_canonical_cover finer bp normal domain geom trial z iz
  let N:=fun x:E3=>if hx:x∈U then (normals x hx).choose else 0
  refine ⟨G,N,ν,normal,?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact (surfaceCartesianEquiv.continuous.comp cg).congr fun x=>by simp [G]
  · intro x hx
    have nx:= (normals x hx).choose_spec
    have ne:N x=(normals x hx).choose:=dite_eq_left hx
    rw [←ne] at nx
    refine ⟨nx.1,nx.2,?_⟩
    intro Q u iu atU
    obtain ⟨z,iz,atZ⟩:=hx
    have same:Q.position u=F z:=surfaceCartesianEquiv.symm.injective (atU.trans atZ.symm)
    have germ:=track.every_actual_disk_through_a_regular_immersed_parameter_point_has_exactly_its_parameter_image_germ bp iz
      (analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt ((geom z iz).1 j))).contDiffAt (geom z iz).2.2 Q iu same
    have ins:F '' Ω∈Filter.map Q.position (𝓝 u):=by rw [germ];exact Filter.image_mem_map (op.mem_nhds iz)
    apply Q.a_limit_of_the_true_original_end_companion_has_the_exact_conormal_derivative_under_moving_recentering iu bp K C R companion (N x)
    · simpa only [atU,R,surfaceEuclidean_toCartesian] using nx.2
    · exact on_a_secondary_center_tending_to_a_nonzero_primary_point_every_bounded_secondary_window_eventually_avoids_each_compact_original_material_set s ap tp az tz q nz ow K ck
    · filter_upwards [ins,isOpen_ball.mem_nhds iu] with j ij jb
      obtain ⟨w,iw,eq⟩:=ij
      have ju:coordinateToEuclidean (Q.position j)∈U:=⟨w,iw,congrArg coordinateToEuclidean eq⟩
      have ev:=glim ⟨_,ju⟩ (fun i=>Q.parameter i j) (coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at jb))
      have out:=surfaceCartesianEquiv.continuous.continuousAt.tendsto.comp ev
      change Tendsto (fun i=>surfaceCartesianEquiv (b i • coordinateToEuclidean (C (Q.parameter i j)) - b i • coordinateToEuclidean (C (v i)))) (l:Filter ℕ) (𝓝 (surfaceCartesianEquiv (g ⟨_,ju⟩))) at out
      simp only [map_sub,map_smul,surfaceCartesian_toEuclidean] at out
      simpa only [G,dite_eq_left ju] using out
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.every_negative_test_leaf_of_a_true_remote_secondary_zoom_has_a_global_physical_primitive_of_its_actual_oriented_conormal
