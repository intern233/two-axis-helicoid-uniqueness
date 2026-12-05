import TwoAxisHelicoid.PaperEveryOrdinaryClosedSpatialCurveOfAnyRemoteNegativeSecondaryLeafHasVanishingPhysicalConormalPeriodThroughTheTrueGlobalCompanionOnItsEntireMaterialImage
import TwoAxisHelicoid.PaperEveryConcentratingSecondaryZoomAtAFirstMergerWithoutAPositiveUnitSingularityHasExactlyTheOriginAsItsSingularSetExactlyTheBasalPlaneAsItsAreaConcentrationSetAndSingleDiskGermsOffThePlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Function Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff
/-- Without secondary unit singularities, every real leaf off the basal
plane has its own global true physical conormal primitive, on either side.
The period statement is on the actual spatial leaf itself. -/
theorem every_off_basal_actual_secondary_leaf_of_a_concentrating_remote_first_merger_zoom_with_no_positive_unit_singularity_has_a_single_valued_conormal_and_all_its_closed_physical_curves_have_zero_period
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (c:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0))
    (none:¬HasPositiveUnitSecondarySingularity D w n):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (c i))
    let b:=fun i=>a i/t i
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (c i) (b i) v)
    let L:=secondaryMaterialTrace s c b D.l
    let A:=trueSecondaryLeafAtlas s c a t D.l D.finer D.marks.positive tp
    Tendsto o (D.l:Filter ℕ) (𝓝 w) →
    Tendsto (fun i=>t i*surfaceCurvatureScale (fun v=>a i • s.position v) (c i)) (D.l:Filter ℕ) atTop →
    ∀x∈L,inner ℝ n x≠0 →
    let U:=A.leaf x
    let S:=fun p:U=>surfaceCartesianEquiv (p:E3)
    ∃(N:E3→E3)(ν:E3→E3)(G:E3→RawSpatialCoordinates),IsGeometricUnitNormalField s.image ν ∧
      ContinuousOn N U ∧ ContinuousOn G U ∧
      (∀x∈U,‖N x‖=1 ∧ ∀ε>0,∃d>0,∀ᶠ i in (D.l:Filter ℕ),∀v:s.carrier,dist (Z i v) x<d →
        dist (ν (coordinateToEuclidean (s.position v))) (N x)<ε) ∧
      (∀(γ:ℝ→U)(e:ℝ)(D:ℝ→L[ℝ] RawSpatialCoordinates),ContinuousAt γ e →
        HasFDerivAt (S ∘ γ) D e →
        HasFDerivAt (fun w=>G (γ w)) ((-(rawCrossContinuous (surfaceCartesianEquiv (N (γ e))))).comp D) e) ∧
      ∀(γ:ℝ→U){u v:ℝ},u≤v → ContinuousOn γ (Icc u v) → ContDiff ℝ 1 (S ∘ γ) → γ u=γ v →
        (∫t in u..v,surfaceCartesianEquiv (N (γ t)) ⨯₃ deriv (S ∘ γ) t)=0 := by
  intro o b Z L A here hot x xm ne U S
  have step (m:E3)(wm:inner ℝ w m=0)(fm:IsFlatBlowdownPlane D.atlas m 0)
      (none':¬HasPositiveUnitSecondarySingularity D w m)(pos:0 < inner ℝ m x):
      ∃X:ℂ→E3,RegularCenteredMaterialTrack c b D.l X unitDiskOpen ∧ X '' unitDiskOpen=U ∧
        (∀z∈unitDiskOpen,(∀j,HarmonicAt (fun w=>(surfaceCartesianEquiv (X w)) j) z) ∧
          ConformalCoordinateDerivatives (surfaceCartesianEquiv ∘ X) z ∧ Injective (fderiv ℝ (surfaceCartesianEquiv ∘ X) z)) ∧
        ∃φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆unitDiskOpen ∧
          (∫z,planeGradientSq φ z-jacobiPotentialDensity (surfaceCartesianEquiv ∘ X) z*(φ z)^2)<0:=by
    obtain ⟨origin,qual⟩:=every_positive_leaf_at_a_concentrating_intermediate_first_merger_zoom_with_no_positive_secondary_unit_singularity_has_only_origin_singular_accumulation_and_nonconstant_positive_height D nz wm fm normal c tp tz none' here hot
    obtain ⟨regular,iso,positive,nonconstant⟩:=qual x xm pos
    have bounded:=fun z zs=>(a_point_of_a_genuine_material_centered_secondary_zoom_has_a_true_uniform_original_curvature_window_iff_it_is_outside_its_secondary_curvature_concentration_set s c D.marks.positive tp D.l z).mpr zs
    obtain ⟨X,tr,onto,_,_,cart,φ,sf,cf,sp,neg⟩:=A.nonconstant_positive_leaf_with_single_singular_accumulation_has_a_negative_compact_test_on_one_actual_conformal_cover D.finer ⟨xm,regular⟩ origin iso bounded (innerSL ℝ m) (by simpa using fm.1.le) positive nonconstant
    exact ⟨X,tr,onto,cart,φ,sf,cf,sp,neg⟩
  have pick:∃m:E3,inner ℝ w m=0 ∧ IsFlatBlowdownPlane D.atlas m 0 ∧ ¬HasPositiveUnitSecondarySingularity D w m ∧ 0 < inner ℝ m x:=by
    rcases lt_or_gt_of_ne ne with neg|pos
    · refine ⟨-n,by rw [inner_neg_right,wh,neg_zero],by simpa only [neg_zero] using flat_plane_neg_normal D.atlas flat,?_,by rwa [inner_neg_left,neg_pos]⟩
      exact fun yes=>none (by simpa only [neg_neg] using a_positive_secondary_unit_singularity_at_a_fixed_physical_contact_also_exists_with_the_opposite_normal D yes)
    · exact ⟨n,wh,flat,none,pos⟩
  obtain ⟨m,wm,fm,none',pos⟩:=pick
  obtain ⟨X,tr,onto,cart,trial⟩:=step m wm fm none' pos
  let F:=surfaceCartesianEquiv ∘ X
  have inv:coordinateToEuclidean ∘ F=X:=funext (fun z=>surfaceEuclidean_toCartesian _)
  have tr':RegularCenteredMaterialTrack c b D.l (coordinateToEuclidean ∘ F) unitDiskOpen:=inv ▸ tr
  have result:=tr'.the_conormal_period_of_every_closed_spatial_curve_is_zero_on_the_whole_image_of_a_remote_negative_secondary_cover D.finer D.marks.positive tp (D.marks.shrinks.mono_left D.finer) tz nz here (Or.inr rfl) cart trial
  dsimp only [] at result
  change X '' ball (0:ℂ) 1=U at onto
  rw [inv,onto] at result
  exact result
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_off_basal_actual_secondary_leaf_of_a_concentrating_remote_first_merger_zoom_with_no_positive_unit_singularity_has_a_single_valued_conormal_and_all_its_closed_physical_curves_have_zero_period
