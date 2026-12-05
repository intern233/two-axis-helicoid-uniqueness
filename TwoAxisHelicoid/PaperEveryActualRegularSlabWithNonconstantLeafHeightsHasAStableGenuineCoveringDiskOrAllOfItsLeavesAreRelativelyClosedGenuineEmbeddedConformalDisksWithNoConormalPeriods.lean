import TwoAxisHelicoid.PaperEveryNonconstantSecondaryHeightGapLeafHasAGenuineHarmonicConformalUnitDiskCoverFollowingTheSameOriginalMaterialAtAllMarksEvenWhenItAccumulatesAtBothFaceSingularities
import TwoAxisHelicoid.PaperAnActualNegativeTestHarmonicConformalCoveringDiskOfARelativelyClosedSecondaryLeafInAnyRegularHeightGapIsItselfAHomeomorphismOntoTheWholeSpatialLeaf
import TwoAxisHelicoid.PaperEveryOrdinaryClosedSpatialCurveOfAnyRemoteNegativeSecondaryLeafHasVanishingPhysicalConormalPeriodThroughTheTrueGlobalCompanionOnItsEntireMaterialImage
import TwoAxisHelicoid.PaperEveryNegativeSecondaryLeafConfinedToAnOpenHeightGapIsEitherIntrinsicallySimplyConnectedOrAccumulatesOnADifferentTrueAreaConcentratingLeafInsideTheSameGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Function Filter Metric Topology Manifold Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff ENNReal
/-- The given disk really covers the intrinsic translated leaf and tracks
the original material everywhere. The Jacobi inequalities below are for
its actual coordinate map. -/
structure SecondaryMaterialConformalCover {s:PaperSurface}{c:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}
    (A:SecondaryBlowdownAtlas s c b l S L)(x:E3)(reg:x∈L\S) where
  P:RiemannUnitDisk→IntrinsicSecondaryLeaf A x
  F:ℂ→RawSpatialCoordinates
  covers:letI:=A.intrinsicLeafTopology reg;IsCoveringMap P
  localDiffeo:letI:=A.intrinsicLeafTopology reg;letI:=A.intrinsicLeafChartedSpace reg;IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ P
  physical:let Z:=coordinateToEuclidean ∘ F;∀z∈unitDiskOpen,HarmonicAt Z z ∧ (⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z)
  agrees:∀v:RiemannUnitDisk,(P v).position=coordinateToEuclidean (F v)
  track:RegularCenteredMaterialTrack c b l (coordinateToEuclidean ∘ F) unitDiskOpen
  onto:(coordinateToEuclidean ∘ F) '' unitDiskOpen=A.leaf x
  geometry:∀z∈unitDiskOpen,(∀j,HarmonicAt (fun w=>F w j) z) ∧ ConformalCoordinateDerivatives F z ∧ Injective (fderiv ℝ F z)
def SecondaryMaterialConformalCover.Stable {s:PaperSurface}{c:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}
    {A:SecondaryBlowdownAtlas s c b l S L}{x:E3}{reg:x∈L\S}(D:SecondaryMaterialConformalCover A x reg):Prop:=
  ∀φ:ℂ→ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆(unitDiskOpen:Set ℂ) →
    0≤∫z,planeGradientSq φ z-jacobiPotentialDensity D.F z*(φ z)^2
/-- A geometric dichotomy for the whole open slab, independent of an
a priori Jacobi test or any bound on the multiplicities. -/
theorem SecondaryBlowdownAtlas.every_regular_slab_of_nonconstant_height_leaves_has_an_actual_stable_disk_cover_or_all_leaves_are_genuine_relatively_closed_conformal_disks_with_zero_conormal_periods
    {s:PaperSurface}{c:ℕ→s.carrier}{a t:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S:Set E3}
    (A:SecondaryBlowdownAtlas s c (fun i=>a i/t i) l S (secondaryMaterialTrace s c (fun i=>a i/t i) l))
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (ap:∀i,0<a i)(tp:∀i,0<t i)(az:Tendsto a (l:Filter ℕ) (𝓝 0))(tz:Tendsto t (l:Filter ℕ) (𝓝 0))
    {w:E3}(nz:w≠0)(ow:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (c i))) (l:Filter ℕ) (𝓝 w))
    (n:E3)(un:‖n‖=1)(lo hi:ℝ)
    (bounded:∀y∉S,∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
      dist (coordinateToEuclidean (centeredCurvatureDilation s.position (c i) (a i/t i) p)) y<R →
        surfaceCurvatureScale (centeredCurvatureDilation s.position (c i) (a i/t i)) p≤B):
    let L:=secondaryMaterialTrace s c (fun i=>a i/t i) l
    let V:={y:E3|inner ℝ n y∈Ioo lo hi}
    (∀y∈V,y∉S) →
    (∀y∈L,y∈V → A.leaf y⊆V ∧ ¬∃d:ℝ,∀p∈A.leaf y,inner ℝ n p=d) →
    (∃y:E3,∃yr:y∈L\S,y∈V ∧ ∃D:SecondaryMaterialConformalCover A y yr,D.Stable) ∨
    ∀x:E3,∀reg:x∈L\S,x∈V → closure (A.leaf x)∩V=A.leaf x ∧
      ∃D:SecondaryMaterialConformalCover A x reg,¬D.Stable ∧
        (∃j:RiemannUnitDisk≃ₜA.leaf x,∀v,(j v:E3)=coordinateToEuclidean (D.F v)) ∧
        ∃N:E3→E3,ContinuousOn N (A.leaf x) ∧ (∀p∈A.leaf x,‖N p‖=1) ∧
          ∀(γ:ℝ→A.leaf x){u v:ℝ},u≤v → ContinuousOn γ (Icc u v) →
            ContDiff ℝ 1 ((fun p:A.leaf x=>surfaceCartesianEquiv (p:E3)) ∘ γ) → γ u=γ v →
            (∫s in u..v,surfaceCartesianEquiv (N (γ s)) ⨯₃ deriv ((fun p:A.leaf x=>surfaceCartesianEquiv (p:E3)) ∘ γ) s)=0 := by
  classical
  intro L V clean qual
  have bp(i):0<a i/t i:=div_pos (ap i) (tp i)
  have disks (x:E3)(xr:x∈L\S)(xv:x∈V):Nonempty (SecondaryMaterialConformalCover A x xr):=by
    obtain ⟨inside,nonconst⟩:=qual x xr.1 xv
    obtain ⟨P,lp,cv,Z,track,onto,_,phys,geom,ag⟩:=A.every_nonconstant_height_leaf_in_a_regular_slab_of_an_actual_secondary_zoom_has_a_genuine_material_harmonic_conformal_unit_disk_cover finer xr bounded n un lo hi (fun y hy=>inside hy) clean nonconst
    let F:=surfaceCartesianEquiv ∘ Z
    have inv:coordinateToEuclidean ∘ F=Z:=funext fun v=>surfaceEuclidean_toCartesian _
    refine ⟨⟨P,F,cv,lp,(by dsimp only [];rw [inv];exact phys),fun v=>(ag v).trans (congrFun inv v).symm,inv ▸ track,?_,geom⟩⟩
    rw [inv,onto]
  by_cases stable:∃y:E3,∃yr:y∈L\S,y∈V ∧ ∃D:SecondaryMaterialConformalCover A y yr,D.Stable
  · exact Or.inl stable
  right
  intro x reg xv
  obtain ⟨inside,_⟩:=qual x reg.1 xv
  obtain ⟨D⟩:=disks x reg xv
  have fail:¬D.Stable:=fun ok=>stable ⟨x,reg,xv,D,ok⟩
  have trial:∃φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆(unitDiskOpen:Set ℂ) ∧
      (∫z,planeGradientSq φ z-jacobiPotentialDensity D.F z*(φ z)^2)<0:=by
    by_contra! bad
    exact fail (fun φ sf cf supp=>bad φ sf cf supp)
  have closedSide(y:E3)(cy:y∈closure (A.leaf x))(yv:y∈V):y∈A.leaf x:=by
    by_contra missing
    have ys:=clean y yv
    have yl:y∈L:=closure_minimal (fun z hz=>(A.leaf_subset_regular reg hz).1) A.closedL cy
    obtain ⟨E⟩:=disks y ⟨yl,ys⟩ yv
    have conc:=A.at_every_regular_spatial_accumulation_point_of_a_different_leaf_the_original_rescaled_surface_areas_concentrate finer normal reg cy missing ys (bounded y ys)
    obtain ⟨z,iz,eq⟩:=E.onto ▸ (A.mem_leaf_self y)
    refine stable ⟨y,⟨yl,ys⟩,yv,E,?_⟩
    change coordinateToEuclidean (E.F z)=y at eq
    rw [←eq] at conc
    exact (E.track.true_area_concentration_at_any_mark_of_a_canonical_harmonic_cover_gives_full_jacobi_stability_in_complex_and_product_coordinates finer bp (Or.inr rfl) E.geometry z iz conc).1
  have home:=A.a_genuine_negative_test_disk_cover_of_a_relatively_closed_regular_height_gap_leaf_is_a_homeomorphism_onto_its_entire_spatial_image finer reg normal D.track D.onto D.geometry trial ap tp az tz nz ow n un lo hi (fun y hy=>inside hy) closedSide D.P D.covers D.agrees
  obtain ⟨N,_,_,_,cn,_,nn,_,period⟩:=D.track.the_conormal_period_of_every_closed_spatial_curve_is_zero_on_the_whole_image_of_a_remote_negative_secondary_cover finer ap tp az tz nz ow (Or.inr rfl) D.geometry trial
  dsimp only [] at cn nn period
  have onto':(coordinateToEuclidean ∘ D.F) '' ball (0:ℂ) 1=A.leaf x:=D.onto
  rw [onto'] at cn nn period
  exact ⟨Set.Subset.antisymm (fun y hy=>closedSide y hy.1 hy.2) (fun y hy=>⟨subset_closure hy,inside hy⟩),D,fail,home,N,cn,fun p hp=>(nn p hp).1,period⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.every_regular_slab_of_nonconstant_height_leaves_has_an_actual_stable_disk_cover_or_all_leaves_are_genuine_relatively_closed_conformal_disks_with_zero_conormal_periods
