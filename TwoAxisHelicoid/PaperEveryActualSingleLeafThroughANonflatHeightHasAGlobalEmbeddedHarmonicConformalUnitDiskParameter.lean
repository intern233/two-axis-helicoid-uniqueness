import TwoAxisHelicoid.PaperEveryLeafSeedAtANonflatHeightOfAnUnmarkedBlowdownLiesOnANonproperTopologicalPlane
import TwoAxisHelicoid.PaperSingleLeafGlobalDiskParameter

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace Manifold
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- A simply connected actual leaf with a positive, varying linear height
has one global harmonic conformal unit disk for its physical position. -/
theorem BlowdownRegularAtlas.a_varying_positive_height_on_a_simply_connected_leaf_gives_a_global_harmonic_conformal_unit_disk
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    {y m:E3}(yr:y∈L \ S)(side:∀z∈A.leaf y,0< inner ℝ m z)
    (vary:∃z∈A.leaf y,inner ℝ m z≠ inner ℝ m y):
    letI:=A.intrinsicLeafTopology yr
    SimplyConnectedSpace (IntrinsicBlowdownLeaf A y) →
    ∃(j:RiemannUnitDisk≃ₜIntrinsicBlowdownLeaf A y)(Z:ℂ→E3),(∀w,(j w).position=Z (w:ℂ)) ∧
      ∀z∈complexUnitDisk,HarmonicAt Z z ∧
        (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧
        Injective (fderiv ℝ Z z) := by
  let _:=A.intrinsicLeafTopology yr
  let _:=A.intrinsicLeafChartedSpace yr
  let _:=A.intrinsicLeaf_isManifold yr
  intro sc
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=y)
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=y)
  obtain ⟨F,loc⟩:=A.simply_connected_varying_positive_height_has_plane_chart yr side vary sc
  obtain ⟨e,src,tar,real,spec⟩:=A.real_plane_cover_harmonic_parameter yr F loc
  let Z:=coordinateToEuclidean ∘ ((Y ∘ F) ∘ e.symm)
  have posEq(z:ℂ):X (F (e.symm z))=Z z:=(surfaceEuclidean_toCartesian _).symm
  have geo(z:ℂ)(hz:z∈e.target):HarmonicAt Z z ∧
    (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧
      Injective (fderiv ℝ Z z):=physical_geometry_of_harmonic_immersion_chart e spec hz
  rcases tar with entire|disk
  · have onto:Surjective e.symm:=fun w=>⟨e w,e.left_inv (src ▸ mem_univ _)⟩
    have harm:∀z,HarmonicAt (X ∘ (F ∘ e.symm)) z:=by
      rw [show X ∘ (F ∘ e.symm)=Z from funext posEq]
      exact fun z=>(geo z (entire ▸ mem_univ _)).1
    have constant:=halfspace_entire_cover_height_constant X (F ∘ e.symm) (F.surjective.comp onto) (innerSL ℝ m) (fun q=>side _ q.mem_leaf) harm
    obtain ⟨z,zy,ne⟩:=vary
    exact False.elim (ne (constant ⟨z,zy⟩ ⟨y,A.mem_leaf_self _⟩))
  · let D:=fullParameterDiffeomorph e src unitDiskOpen disk real
    exact ⟨D.toHomeomorph.trans F,Z,fun w=>posEq w,fun z hz=>geo z (disk ▸ hz)⟩

/-- Each actual leaf through any nonflat height of an unmarked blowdown
admits one embedded harmonic conformal disk onto its entire spatial image. -/
theorem every_leaf_through_a_nonflat_height_of_an_arbitrary_original_blowdown_is_an_embedded_harmonic_conformal_unit_disk_in_three_space
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}(central:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S)(gap:¬IsFlatBlowdownPlane A n (inner ℝ y n)):
    ∃(j:RiemannUnitDisk≃ₜ(A.leaf y))(Z:ℂ→E3),(∀w,(j w:E3)=Z (w:ℂ)) ∧
      ∀z∈complexUnitDisk,HarmonicAt Z z ∧
        (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧
        Injective (fderiv ℝ Z z) := by
  obtain ⟨N,nc,unit,orth⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨single,_,⟨hom⟩⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image
    s finer sh A blow regular hits outside N nc unit orth central yr gap
  let _:=A.intrinsicLeafTopology yr
  have sc:SimplyConnectedSpace (IntrinsicBlowdownLeaf A y):=hom.symm.toHomotopyEquiv.simplyConnectedSpace
  have noS(z:E3)(eq:inner ℝ z n=inner ℝ y n):z∉S:=by
    intro sz
    apply gap
    by_cases nz:z=0
    · rw [nz,inner_zero_left] at eq;exact eq ▸ central
    exact eq ▸ a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s finer sh A blow regular hits outside A.closedL central z sz nz
  have vary:∃z∈A.leaf y,inner ℝ z n≠ inner ℝ y n:=by
    by_contra! fixed
    exact gap (an_entire_constant_height_leaf_with_a_countable_singular_slice_gives_a_genuine_flat_blowdown_plane s finer A blow regular hits outside yr central.1 fixed
      (countable_empty.mono (fun q h=>(noS q h.2 h.1).elim)))
  obtain ⟨z,zy,ne⟩:=vary
  have both:∃m:E3,(∀v∈A.leaf y,0< inner ℝ m v) ∧ ∃z∈A.leaf y,inner ℝ m z≠ inner ℝ m y:=by
    rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s finer sh A blow regular hits outside central yr (fun e=>gap (e ▸ central)) with pos|neg
    · exact ⟨n,fun v hv=>by rw [real_inner_comm v n];exact pos v hv,z,zy,by simpa only [real_inner_comm n z,real_inner_comm n y] using ne⟩
    · exact ⟨-n,fun v hv=>by rw [inner_neg_left,real_inner_comm v n];exact neg_pos.mpr (neg v hv),z,zy,by simpa only [inner_neg_left,ne_eq,neg_inj,real_inner_comm n z,real_inner_comm n y] using ne⟩
  obtain ⟨m,side,varies⟩:=both
  obtain ⟨j,Z,agree,geo⟩:=A.a_varying_positive_height_on_a_simply_connected_leaf_gives_a_global_harmonic_conformal_unit_disk yr side varies sc
  have emb:=A.single_leaf_position_isEmbedding finer yr (fun z hz=>regular z hz.2) hits N nc unit orth single
  let k:IntrinsicBlowdownLeaf A y≃ₜ(A.leaf y):=
    {toFun:=fun x=>⟨x.position,x.mem_leaf⟩,invFun:=fun x=>⟨x.val,x.property⟩,
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,continuous_toFun:=emb.continuous.subtype_mk _,
     continuous_invFun:=emb.continuous_iff.mpr continuous_subtype_val}
  exact ⟨j.trans k,Z,agree,geo⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.a_varying_positive_height_on_a_simply_connected_leaf_gives_a_global_harmonic_conformal_unit_disk
#print axioms TwoAxisHelicoid.Paper.every_leaf_through_a_nonflat_height_of_an_arbitrary_original_blowdown_is_an_embedded_harmonic_conformal_unit_disk_in_three_space
