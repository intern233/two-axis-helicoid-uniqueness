import TwoAxisHelicoid.PaperEveryNonplanarSecondaryHotMarkIsATrueCurvatureSingularityOrSharesItsExactHeightWithAGenuineNonflatInfiniteSheetDiskOrHasTrueHorizontalAnalyticLeafPathsToEverySphere
import TwoAxisHelicoid.PaperAtEveryTrueFirstMergerOneAndTheSameOriginalSecondaryZoomContainsAnInnerPositiveHotSingularityOrNonplanarMarkedDiskItsEntireHorizontalMaterialTraceAndAnOuterFullSolidAngleBand
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff ENNReal unitInterval
/-- All geometric alternatives, original hot marks and the outer band occur
on one and the same true secondary magnification of every first merger. -/
theorem every_true_first_merger_has_one_actual_secondary_zoom_with_an_outer_full_direction_band_and_an_inner_positive_hot_mark_resolved_by_a_true_singularity_or_an_infinite_nonflat_sheet_or_unbounded_exact_analytic_leaf_levels
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃n:E3,∃flat:IsFlatBlowdownPlane D.atlas n 0,∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃C>(0:ℝ),∃ε>(0:ℝ),∃K>(1:ℝ),∃J>(1:ℝ),∃η>(0:ℝ),∀δ∈Ioo (0:ℝ) η,
    ∃t:ℕ→ℝ,(∀i,0<t i) ∧ Tendsto t (D.l:Filter ℕ) (𝓝 0) ∧ ∃c v:ℕ→s.carrier,∃z:E3,
      let o:=fun i=>a i • coordinateToEuclidean (s.position (c i))
      let b:=fun i=>a i/t i
      let Y:=fun i=>centeredCurvatureDilation s.position (c i) (b i)
      let Z:=fun i q=>coordinateToEuclidean (Y i q)
      let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
      let L:=materialSetTrace D.l (fun i=>range (Z i))
      let M:=areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' U)) (D.l:Filter ℕ)
      let H:=fun u:E3=>inner ℝ n u
      let α:=inner ℝ z n
      Tendsto o (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto (fun i=>t i*surfaceCurvatureScale (fun q=>a i • s.position q) (c i)) (D.l:Filter ℕ) atTop ∧
      ‖z‖≤C ∧ α∈Icc (1/4:ℝ) 3 ∧ Tendsto (fun i=>Z i (v i)) (D.l:Filter ℕ) (𝓝 z) ∧
      (∀ᶠ i in (D.l:Filter ℕ),ε/2<surfaceCurvatureScale (Y i) (v i)) ∧
      (z∈S ∨ ∃Q:CenteredOriginalLimitDisk s c b D.l,coordinateToEuclidean (Q.position 0)=z ∧
        (∀ᶠ i in (D.l:Filter ℕ),Q.parameter i 0=v i) ∧ ∀m:E3,‖m‖=1 → ∀h:ℝ,¬HasCenteredOriginalFlatGerm s c b D.l m h z) ∧
      (∀R>0,∃Γ:Set E3,IsCompact Γ ∧ IsConnected Γ ∧ z∈Γ ∧ Γ⊆L∩{q:E3|inner ℝ q n=α} ∧ ∃q∈Γ,dist q z=R) ∧
      (∀u:ℂ,‖u‖=1 → ∀d∈Icc δ (2*δ),∃r∈Icc (α/(K*δ)) (J*(α/(K*δ))),r • (concentrationPlaneInclusion flat.1 u+d • n)∈L) ∧
      (z∈S ∨
        (∃u∈L,u∈M\S ∧ H u=H z ∧ (∀m:E3,‖m‖=1 → ∀h:ℝ,¬HasCenteredOriginalFlatGerm s c b D.l m h u) ∧
          ∃Q:CenteredOriginalLimitDisk s c b D.l,coordinateToEuclidean (Q.position 0)=u ∧
            UnboundedHeightMultiplicity (D.l:Filter ℕ) (fun i h=>u+h • euclideanUnitChartNormal Q.position 0∈range (Z i))) ∨
        ((∀u:E3,H u=H z → u∉S ∧ u∉M) ∧ ∀R>0,∀e>0,∃u:E3,dist u z=R ∧ ∃γ:Path z u,
          (∀j:I,γ j∈L ∧ H (γ j)=H z ∧ dist (γ j) z<R+e) ∧
          ∀j:I,∃Q:CenteredOriginalLimitDisk s c b D.l,coordinateToEuclidean (Q.position 0)=γ j ∧
            Filter.map γ (𝓝 j) ≤ Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 (0:ℂ)))) := by
  obtain ⟨ν,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨n,flat,w,ws,wh,wu,C,cp,ε,ep,K,kp,J,jp,η,hp,make⟩:=every_first_merger_has_one_actual_original_secondary_zoom_with_a_positive_hot_singularity_or_nonplanar_true_centered_disk_an_unbounded_horizontal_trace_through_its_center_and_a_full_band_of_outer_original_support_on_the_same_scale D
  have nz:w≠0:=by rintro rfl;rw [norm_zero] at wu;norm_num at wu
  refine ⟨n,flat,w,ws,wh,wu,C,cp,ε,ep,K,kp,J,jp,η,hp,?_⟩
  intro δ near
  obtain ⟨t,tp,tz,c,v,z,here,grow,zb,height,zoom,heat,hot,connected,band⟩:=make δ near
  refine ⟨t,tp,tz,c,v,z,here,grow,zb,height,zoom,heat,hot,connected,band,?_⟩
  apply each_nonplanar_hot_mark_of_a_true_concentrating_secondary_first_merger_zoom_is_itself_singular_or_has_a_nonflat_infinite_sheet_disk_at_its_exact_height_or_reaches_every_sphere_on_its_own_regular_horizontal_leaf_level D nz wh flat normal c v tp tz here grow zoom
  exact hot.imp_right (fun ⟨_,_,_,no⟩=>no)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_first_merger_has_one_actual_secondary_zoom_with_an_outer_full_direction_band_and_an_inner_positive_hot_mark_resolved_by_a_true_singularity_or_an_infinite_nonflat_sheet_or_unbounded_exact_analytic_leaf_levels
