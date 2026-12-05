import TwoAxisHelicoid.PaperAnyNonflatLeafUnboundedAboveOfAnUnmarkedOriginalBlowdownLiesAboveAGreatestGenuineFlatPlaneAndHasRegularContactsAtDenseFiniteConjugateValues
import TwoAxisHelicoid.PaperEveryConjugateWindowOnEitherFaceOfABoundedNonflatLeafOfAnArbitraryBlowdownHasAnActualRegularFiniteJointContact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

private theorem spatial_part_of_a_joint_material_contact
    {D:Set E3}(j:RiemannUnitDisk≃ₜD){Z:ℂ→E3}(ag:∀w,(j w:E3)=Z (w:ℂ))
    {H:ℂ→ℂ}{q:E3}{v:ℂ}(joint:(q,v)∈closure ((fun z=>(Z z,H z)) '' complexUnitDisk)):q∈closure D:=by
  have lands:((fun z=>(Z z,H z)) '' complexUnitDisk)⊆Prod.fst ⁻¹' closure D:=by
    rintro _ ⟨z,hz,rfl⟩
    change Z z∈closure D
    exact subset_closure ((ag ⟨z,hz⟩) ▸ (j ⟨z,hz⟩).property)
  exact (closure_minimal lands (isClosed_closure.preimage continuous_fst)) joint

/-- Starting on any regular leaf, an actual full plane at a height
between the starting height and zero is reached in its physical closure
at a regular material point. -/
theorem every_regular_leaf_of_any_unmarked_original_blowdown_has_a_regular_spatial_contact_with_a_genuine_plane_at_most_as_far_from_the_core_as_its_starting_height
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}(central:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S):
    ∃c:ℝ,(|c|< |inner ℝ y n| ∨ c=inner ℝ y n) ∧ IsFlatBlowdownPlane A n c ∧ ∃q∈L \ S,inner ℝ q n=c ∧ q∈closure (A.leaf y):=by
  by_cases flat:IsFlatBlowdownPlane A n (inner ℝ y n)
  · exact ⟨_,Or.inr rfl,flat,y,yr,rfl,subset_closure (A.mem_leaf_self y)⟩
  have side(m:E3)(fc:IsFlatBlowdownPlane A m 0)(pos:0< inner ℝ y m)(gap:¬IsFlatBlowdownPlane A m (inner ℝ y m)):
      ∃c:ℝ,0≤c ∧ c< inner ℝ y m ∧ IsFlatBlowdownPlane A m c ∧ ∃q∈L \ S,inner ℝ q m=c ∧ q∈closure (A.leaf y):=by
    by_cases ub:∀T:ℝ,∃z∈A.leaf y,T< inner ℝ z m
    · obtain ⟨c,low,high,fc,_,_,j,Z,H,ag,_,_,_,_,contacts⟩:=any_nonflat_actual_leaf_unbounded_above_has_a_highest_genuine_plane_and_dense_finite_joint_contacts_at_regular_points_of_that_plane s finer sh A blow regular hits outside fc yr gap ub
      obtain ⟨b,_,q,qr,qc,hit⟩:=contacts 0 1 zero_lt_one
      exact ⟨c,low,high,fc,q,qr,qc,spatial_part_of_a_joint_material_contact j ag hit⟩
    push Not at ub
    obtain ⟨B,cap⟩:=ub
    have allpos:∀z∈A.leaf y,0< inner ℝ z m:=by
      rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s finer sh A blow regular hits outside fc yr pos.ne' with plus|minus
      · exact plus
      · exact (pos.not_gt (minus y (A.mem_leaf_self y))).elim
    have bounded:∃H:ℝ,∀z∈A.leaf y,|inner ℝ z m|≤H:=⟨B,fun z hz=>(abs_of_pos (allpos z hz)).symm ▸ cap z hz⟩
    obtain ⟨u,_,v,_,fu,fv,miss,j,Z,H,ag,_,_,hgt,full,contacts⟩:=the_regular_spatial_contacts_of_every_bounded_nonflat_leaf_of_an_unmarked_original_blowdown_are_dense_in_both_conjugate_face_lines s finer sh A blow regular hits outside fc yr gap bounded
    obtain ⟨w,hw⟩:=j.surjective (⟨y,A.mem_leaf_self y⟩:A.leaf y)
    have eq:Z (w:ℂ)=y:=(ag w).symm.trans (congrArg Subtype.val hw)
    have h:H (w:ℂ)∈closure (H '' complexUnitDisk):=subset_closure (mem_image_of_mem H w.property)
    rw [full] at h
    change (H (w:ℂ)).re∈Icc _ _ at h
    rw [hgt _ w.property,eq] at h
    have cpos:0≤ inner ℝ u m:=le_of_not_gt (fun neg=>miss 0 ⟨neg,pos.trans_le h.2⟩ fc)
    obtain ⟨b,_,q,qr,qc,hit⟩:=contacts _ (Or.inl rfl) 0 1 zero_lt_one
    exact ⟨_,cpos,h.1.lt_of_ne (fun e=>gap (e ▸ fu)),fu,q,qr,qc,spatial_part_of_a_joint_material_contact j ag hit⟩
  rcases lt_trichotomy (inner ℝ y n) 0 with neg|zero|pos
  · have fc:IsFlatBlowdownPlane A (-n) 0:=by simpa only [neg_zero] using reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane.mpr central
    have gap:¬IsFlatBlowdownPlane A (-n) (inner ℝ y (-n)):=by rwa [inner_neg_right,reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane]
    obtain ⟨c,cp,le,fc,q,qr,qc,hit⟩:=side (-n) fc (by rw [inner_neg_right];exact neg_pos.mpr neg) gap
    rw [inner_neg_right] at le qc
    exact ⟨-c,Or.inl (by rw [abs_neg,abs_of_nonneg cp,abs_of_neg neg];exact le),
      reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane.mp (by simpa only [neg_neg] using fc),q,qr,by linarith,hit⟩
  · exact (flat (zero ▸ central)).elim
  · obtain ⟨c,cp,le,fc,q,qr,qc,hit⟩:=side n central pos flat
    exact ⟨c,Or.inl (by rw [abs_of_nonneg cp,abs_of_pos pos];exact le),fc,q,qr,qc,hit⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_regular_leaf_of_any_unmarked_original_blowdown_has_a_regular_spatial_contact_with_a_genuine_plane_at_most_as_far_from_the_core_as_its_starting_height
