import TwoAxisHelicoid.PaperEveryNegativeTestSecondaryLeafOfATrueRemoteZoomOfTheOriginalSurfaceHasAGenuineSingleValuedSpatialConjugateWhoseDerivativeIsTheOrientedConormalOnEveryActualDisk
import TwoAxisHelicoid.PaperTheEntireSpatialImageOfEachGenuineNegativeSecondaryCanonicalCoverIsLocallyOneTruePhysicalDiskAtEveryPointAndItsSignedOriginalNormalVariesContinuously
import TwoAxisHelicoid.PaperImmersedConormalChainRule
import TwoAxisHelicoid.PaperGlobalClosedConormalIntegral
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Function Filter Metric Topology Manifold Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
/-- On the physical image of a true negative-test leaf every closed C¹ spatial
curve has zero conormal period, including curves which do not close on its
canonical covering parameter. The unit normal is the signed limit of
the original geometric normal. -/
theorem RegularCenteredMaterialTrack.the_conormal_period_of_every_closed_spatial_curve_is_zero_on_the_whole_image_of_a_remote_negative_secondary_cover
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
    let S:=fun p:U=>surfaceCartesianEquiv (p:E3)
    let b:=fun i=>a i/t i
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    ∃(N:E3→E3)(ν:E3→E3)(G:E3→RawSpatialCoordinates),IsGeometricUnitNormalField s.image ν ∧
      ContinuousOn N U ∧ ContinuousOn G U ∧
      (∀x∈U,‖N x‖=1 ∧ ∀ε>0,∃d>0,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) x<d →
        dist (ν (coordinateToEuclidean (s.position v))) (N x)<ε) ∧
      (∀(γ:ℝ→U)(e:ℝ)(D:ℝ→L[ℝ] RawSpatialCoordinates),ContinuousAt γ e →
        HasFDerivAt (S ∘ γ) D e →
        HasFDerivAt (fun w=>G (γ w)) ((-(rawCrossContinuous (surfaceCartesianEquiv (N (γ e))))).comp D) e) ∧
      ∀(γ:ℝ→U){u v:ℝ},u≤v → ContinuousOn γ (Icc u v) → ContDiff ℝ 1 (S ∘ γ) → γ u=γ v →
        (∫t in u..v,surfaceCartesianEquiv (N (γ t)) ⨯₃ deriv (S ∘ γ) t)=0 := by
  intro U S b Z
  obtain ⟨G,N,ν,normal,cG,nd⟩:=track.every_negative_test_leaf_of_a_true_remote_secondary_zoom_has_a_global_physical_primitive_of_its_actual_oriented_conormal finer ap tp az tz nz ow domain geom trial
  have bp (i):0<b i:=div_pos (ap i) (tp i)
  have cN:ContinuousOn N U:=by
    apply a_signed_normal_uniformly_approached_by_all_original_material_marks_at_each_trace_point_is_spatially_continuous Z
      (fun v=>ν (coordinateToEuclidean (s.position v))) U N _ (fun x ix=>(nd x ix).2.1)
    rintro x ⟨z,iz,rfl⟩
    obtain ⟨Q,u,iu,eq,_⟩:=track.germ z iz
    refine ⟨fun i=>Q.parameter i u,?_⟩
    rw [←eq]
    exact coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at iu)
  have law (γ:ℝ→U)(e:ℝ)(D:ℝ→L[ℝ] RawSpatialCoordinates)(cg:ContinuousAt γ e)(hd:HasFDerivAt (S ∘ γ) D e):
      HasFDerivAt (fun w=>G (γ w)) ((-(rawCrossContinuous (surfaceCartesianEquiv (N (γ e))))).comp D) e:=by
    obtain ⟨z,iz,eq⟩:=(γ e).property
    obtain ⟨Q,u,iu,ee,_⟩:=track.germ z iz
    have eU:coordinateToEuclidean (Q.position u)=(γ e:E3):=ee.trans eq
    have equal:=track.at_each_mark_of_a_negative_test_cover_the_entire_spatial_image_has_exactly_the_germ_of_each_actual_disk finer bp normal domain geom trial (γ e) (γ e).property Q u iu eU
    have within:Tendsto (fun w=>(γ w:E3)) (𝓝 e) (𝓝[U] (γ e:E3)):=tendsto_nhdsWithin_iff.mpr
      ⟨continuous_subtype_val.continuousAt.tendsto.comp cg.tendsto,Eventually.of_forall fun w=>(γ w).property⟩
    rw [equal] at within
    let Ψ:=G ∘ coordinateToEuclidean
    let T:=-(rawCrossContinuous (surfaceCartesianEquiv (N (γ e))))
    have dQ:HasFDerivAt (Ψ ∘ Q.position) (T.comp (fderiv ℝ Q.position u)) u:=by
      simpa only [Ψ,Function.comp_def,T,ContinuousLinearMap.neg_comp] using (nd _ (γ e).property).2.2 Q u iu eU
    have d:=immersed_conormal_chain_rule (Q.analytic u iu).contDiffAt (Q.regular u iu) T dQ hd
      (show S (γ e)=Q.position u by rw [←surfaceCartesian_toEuclidean (Q.position u),eU])
      (fun V vv=>by
        have im:(coordinateToEuclidean ∘ Q.position) '' V∈Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 u):=Filter.image_mem_map vv
        filter_upwards [within im] with t ht
        obtain ⟨k,ik,ek⟩:=ht
        refine ⟨k,ik,?_⟩
        rw [←surfaceCartesian_toEuclidean (Q.position k)]
        exact congrArg surfaceCartesianEquiv ek)
    simpa only [Ψ,S,Function.comp_def,surfaceEuclidean_toCartesian] using d
  refine ⟨N,ν,G,normal,cN,cG,fun x ix=>⟨(nd x ix).1,(nd x ix).2.1⟩,law,?_⟩
  intro γ u v ord cg sf eq
  exact exact_physical_closed_conormal_integral S (fun x:U=>N x) (fun x:U=>G x)
    (continuousOn_iff_continuous_domRestrict.mp cN) (continuousOn_iff_continuous_domRestrict.mp cG) law γ ord cg sf eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.the_conormal_period_of_every_closed_spatial_curve_is_zero_on_the_whole_image_of_a_remote_negative_secondary_cover
