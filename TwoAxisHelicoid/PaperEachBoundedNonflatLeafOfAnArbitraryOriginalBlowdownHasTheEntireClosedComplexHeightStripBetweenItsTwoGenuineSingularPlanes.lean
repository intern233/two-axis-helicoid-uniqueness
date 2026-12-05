import TwoAxisHelicoid.PaperEveryActualSingleLeafThroughANonflatHeightHasAGlobalEmbeddedHarmonicConformalUnitDiskParameter
import TwoAxisHelicoid.PaperEveryFlatPlaneBeyondAnyOneSidedNonzeroSingularEndpointOfAnyOriginalBlowdownForcesAnotherGenuineSingularity
import TwoAxisHelicoid.PaperHarmonicMinorantsOnEmbeddedAxialSlabDisks
import TwoAxisHelicoid.PaperEveryBoundaryConjugateHeightOccursAtEachPhysicalFace
import TwoAxisHelicoid.PaperHalfspacePhysicalCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace Manifold
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- The complex height of any relatively closed conformal minimal disk in
a finite slab fills its closed strip in the closure, for any normal and
without symmetry of either the spatial surface or its parametrization. -/
theorem a_relatively_closed_physical_harmonic_conformal_disk_in_any_finite_slab_has_the_entire_closed_complex_height_strip
    {D:Set E3}(j:RiemannUnitDisk≃ₜD){Z:ℂ→E3}(agree:∀w,(j w:E3)=Z (w:ℂ))
    (geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    {n:E3}(nu:‖n‖=1){a b:ℝ}(slab:∀z∈D,inner ℝ z n∈Ioo a b)
    (closed:∀z∈closure D,inner ℝ z n∈Ioo a b → z∈D):
    ∃F:ℂ→ℂ,AnalyticOnNhd ℂ F complexUnitDisk ∧
      (∀z∈complexUnitDisk,(F z).re=inner ℝ (Z z) n) ∧
      closure (F '' complexUnitDisk)=Complex.re ⁻¹' Icc a b := by
  obtain ⟨O,align⟩:=exists_isometry_with_prescribed_third_coordinate n nu
  let Y:=O ∘ Z
  let U:=O '' D
  let k:D≃ₜU:=O.toHomeomorph.image D
  let j':RiemannUnitDisk≃ₜU:=j.trans k
  have ja(w:RiemannUnitDisk):(j' w:E3)=Y (w:ℂ):=congrArg O (agree w)
  have shape(z:ℂ)(hz:z∈complexUnitDisk):HarmonicAt Y z ∧
      (inner ℝ (fderiv ℝ Y z 1) (fderiv ℝ Y z I)=0 ∧ ‖fderiv ℝ Y z 1‖=‖fderiv ℝ Y z I‖) ∧ Injective (fderiv ℝ Y z):=by
    let T:=O.toContinuousLinearEquiv.toContinuousLinearMap
    have data:=geo z hz
    have der:fderiv ℝ Y z=T.comp (fderiv ℝ Z z):=(T.hasFDerivAt.comp z (data.1.1.differentiableAt two_ne_zero).hasFDerivAt).fderiv
    refine ⟨data.1.comp_CLM T,?_,?_⟩
    · rw [der]
      change inner ℝ (O (fderiv ℝ Z z 1)) (O (fderiv ℝ Z z I))=0 ∧ ‖O (fderiv ℝ Z z 1)‖=‖O (fderiv ℝ Z z I)‖
      simpa only [O.inner_map_map,O.norm_map] using data.2.1
    · rw [der];exact O.injective.comp data.2.2
  have yh(z:E3):inner ℝ (O z) e3=inner ℝ z n:=(inner_e3 _).trans (align z)
  have bounds:∀z∈U,inner ℝ z e3∈Ioo a b:=by rintro _ ⟨z,zd,rfl⟩;rw [yh];exact slab _ zd
  have cl:∀z∈closure U,inner ℝ z e3∈Ioo a b → z∈U:=by
    intro z zu zrange
    have pull:closure U⊆O.symm ⁻¹' closure D:=closure_minimal (by rintro _ ⟨v,vd,rfl⟩;simpa only [mem_preimage,O.symm_apply_apply] using subset_closure vd) (isClosed_closure.preimage O.symm.continuous)
    have hv:inner ℝ (O.symm z) n=inner ℝ z e3:=by rw [←yh,O.apply_symm_apply]
    exact ⟨O.symm z,closed _ (pull zu) (hv ▸ zrange),O.apply_symm_apply _⟩
  let h:=fun z:ℂ=>inner ℝ (Z z) n
  have hh:HarmonicOnNhd h (ball (0:ℂ) 1):=by
    intro z hz
    have eq:h=(innerSL ℝ n) ∘ Z:=funext (fun w=>real_inner_comm n (Z w))
    rw [eq];exact (geo _ hz).1.comp_CLM _
  obtain ⟨F,an,re⟩:=hh.exists_analyticOnNhd_ball_re_eq
  refine ⟨F,an,fun z hz=>re hz,disjoint_slab_boundaries_force_full_closed_complex_height_strip an ?_ ?_⟩
  · intro z hz
    have eq:(F z).re=h z:=re hz
    rw [eq]
    exact slab _ ((agree ⟨z,hz⟩) ▸ (j ⟨z,hz⟩).property)
  · intro u hu minor
    apply actual_closed_subslab_disk_has_no_common_harmonic_height_minorant j' ja shape (Or.inr rfl) bounds cl hu
    intro z hz
    have eq:inner ℝ (Y z) e3=(F z).re:=(yh _).trans (re hz).symm
    rw [eq];exact minor z hz

/-- The whole closed height-conjugate strip between two actual singular
planes is realized in the closure of the analytic height image of every
bounded nonflat actual leaf. -/
theorem every_bounded_nonflat_leaf_of_an_arbitrary_original_blowdown_has_the_entire_closed_complex_height_strip_between_its_two_actual_singular_planes
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}(central:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S)(gap:¬IsFlatBlowdownPlane A n (inner ℝ y n))
    (bound:∃H:ℝ,∀z∈A.leaf y,|inner ℝ z n|≤H):
    ∃u∈S,∃v∈S,IsFlatBlowdownPlane A n (inner ℝ u n) ∧ IsFlatBlowdownPlane A n (inner ℝ v n) ∧
      (∀c∈Ioo (inner ℝ u n) (inner ℝ v n),¬IsFlatBlowdownPlane A n c) ∧
      (∀z∈A.leaf y,inner ℝ z n∈Ioo (inner ℝ u n) (inner ℝ v n)) ∧
      (∀z∈closure (A.leaf y),inner ℝ z n∈Ioo (inner ℝ u n) (inner ℝ v n) → z∈A.leaf y) ∧
      ∃(j:RiemannUnitDisk≃ₜ(A.leaf y))(Z:ℂ→E3)(F:ℂ→ℂ),(∀w,(j w:E3)=Z (w:ℂ)) ∧
      (∀z∈complexUnitDisk,HarmonicAt Z z ∧
        (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z)) ∧
      AnalyticOnNhd ℂ F complexUnitDisk ∧ (∀z∈complexUnitDisk,(F z).re=inner ℝ (Z z) n) ∧
      closure (F '' complexUnitDisk)=Complex.re ⁻¹' Icc (inner ℝ u n) (inner ℝ v n) := by
  obtain ⟨u,su,v,sv,fu,fv,inside,miss⟩:=each_prescribed_central_normal_detects_actual_curvature_singularities_on_both_faces_of_every_bounded_nonflat_leaf
    s finer sh A blow regular hits outside central yr gap bound
  obtain ⟨j,Z,ag,geo⟩:=every_leaf_through_a_nonflat_height_of_an_arbitrary_original_blowdown_is_an_embedded_harmonic_conformal_unit_disk_in_three_space s finer sh A blow regular hits outside central yr gap
  obtain ⟨N,nc,unit,orth⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  let I:=Ioo (inner ℝ u n) (inner ℝ v n)
  let U:={z:E3|inner ℝ z n∈I}
  have uo:IsOpen U:=isOpen_Ioo.preimage (continuous_id.inner continuous_const)
  have ns(z:E3)(zz:z∈U):z∉S:=by
    intro sz
    apply miss _ zz
    by_cases zn:z=0
    · simpa only [zn,inner_zero_left] using central
    exact a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s finer sh A blow regular hits outside A.closedL central z sz zn
  have nd(z:E3)(zz:z∈L∩U):¬HasDoubleNormalSheets s N a l S L z:=fun d=>miss _ zz.2
    (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet s finer sh A blow regular hits outside nc unit orth central d)
  have cl:=single_sheet_leaf_closed_in_regular_open_set finer A regular hits outside nc unit orth uo ns nd
    (show y∈L∩U from ⟨yr.1,inside y (A.mem_leaf_self _)⟩)
  obtain ⟨F,an,he,strip⟩:=a_relatively_closed_physical_harmonic_conformal_disk_in_any_finite_slab_has_the_entire_closed_complex_height_strip j ag geo central.1 inside
    (fun z zc h=>(cl ▸ (show z∈closure (A.leaf y)∩U from ⟨zc,h⟩)).1)
  exact ⟨u,su,v,sv,fu,fv,miss,inside,fun z zc h=>(cl ▸ (show z∈closure (A.leaf y)∩U from ⟨zc,h⟩)).1,j,Z,F,ag,geo,an,he,strip⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_relatively_closed_physical_harmonic_conformal_disk_in_any_finite_slab_has_the_entire_closed_complex_height_strip
#print axioms TwoAxisHelicoid.Paper.every_bounded_nonflat_leaf_of_an_arbitrary_original_blowdown_has_the_entire_closed_complex_height_strip_between_its_two_actual_singular_planes
