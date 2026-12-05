import TwoAxisHelicoid.PaperEveryConjugateWindowOnEitherFaceOfABoundedNonflatLeafOfAnArbitraryBlowdownHasAnActualRegularFiniteJointContact
import TwoAxisHelicoid.PaperEveryPairOfFiniteJointContactsOfAnUnmarkedPhysicalMinimalDiskWithAnOriginalCompanionHasActualMaterialDifferenceSamples
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- For every prescribed material end companion, its unreferenced
rescaled height differences on any chosen pair of genuine gap faces
are dense in the entire real line. Both spatial limits belong to
regular material of the specified planes on the same original blowdown. -/
theorem actual_unreferenced_material_end_companion_differences_between_any_two_faces_of_a_bounded_nonflat_leaf_of_any_unmarked_blowdown_are_dense_in_the_entire_real_line
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}(central:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S)(gap:¬IsFlatBlowdownPlane A n (inner ℝ y n))
    (bound:∃H:ℝ,∀z∈A.leaf y,|inner ℝ z n|≤H)
    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖):
    ∃u∈S,∃v∈S,IsFlatBlowdownPlane A n (inner ℝ u n) ∧ IsFlatBlowdownPlane A n (inner ℝ v n) ∧
      inner ℝ y n∈Ioo (inner ℝ u n) (inner ℝ v n) ∧
      (∀c∈Ioo (inner ℝ u n) (inner ℝ v n),¬IsFlatBlowdownPlane A n c) ∧
      ∀c:ℝ,c=inner ℝ u n ∨ c=inner ℝ v n → ∀e:ℝ,e=inner ℝ u n ∨ e=inner ℝ v n →
        ∀T:ℝ,∀d>0,∃t:ℝ,|t-T|<d ∧ ∃q∈L \ S,∃r∈L \ S,inner ℝ q n=c ∧ inner ℝ r n=e ∧
          ∃p b:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 q) ∧
            Tendsto (fun j=>a j • coordinateToEuclidean (s.position (b j))) (l:Filter ℕ) (𝓝 r) ∧
            Tendsto (fun j=>inner ℝ (a j • coordinateToEuclidean (Y (p j))-a j • coordinateToEuclidean (Y (b j))) n) (l:Filter ℕ) (𝓝 t):=by
  obtain ⟨u,su,v,sv,fu,fv,miss,j,Z,H,ag,geo,an,hgt,full,contacts⟩:=
    the_regular_spatial_contacts_of_every_bounded_nonflat_leaf_of_an_unmarked_original_blowdown_are_dense_in_both_conjugate_face_lines
      s finer sh A blow regular hits outside central yr gap bound
  obtain ⟨N,nc,unit,orth⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  have single:=(every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s finer sh A blow regular hits outside N nc unit orth central yr gap).1
  let D:=A.leaf y
  have same:D\{0}=D:=by
    ext z
    refine ⟨fun h=>h.1,fun h=>⟨h,?_⟩⟩
    rintro rfl
    rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s finer sh A blow regular hits outside central yr (fun e=>gap (e ▸ central)) with pos|neg
    · simpa only [inner_zero_left,lt_self_iff_false] using pos 0 h
    · simpa only [inner_zero_left,lt_self_iff_false] using neg 0 h
  have traces:=A.single_leaf_actual_conormal_and_all_prescribed_original_companion_traces finer regular hits outside yr N nc unit orth single sh K Y R ck rc ru ro companion
  change ∃G:PhysicalLeafConormalData (D\{0}),OriginalEndCompanionTrace s a l Y (D\{0}) G.primitive at traces
  rw [same] at traces
  obtain ⟨G,tr⟩:=traces
  have maps(z:ℂ)(zd:z∈complexUnitDisk):Z z∈D:=(ag ⟨z,zd⟩) ▸ (j ⟨z,zd⟩).property
  have material(x:E3)(xd:x∈D):∃p:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 x):=by
    obtain ⟨p,cv⟩:=local_set_hits_have_full_converging_selection _ (hits x (A.leaf_subset_regular yr xd).1)
    exact ⟨p,cv.mono_left finer⟩
  obtain ⟨σ,sign,pairs⟩:=each_pair_of_finite_joint_disk_contacts_is_realized_by_the_same_filter_original_end_companion_differences
    finer Y maps geo G tr material an hgt
  obtain ⟨w,hw⟩:=j.surjective (⟨y,A.mem_leaf_self y⟩:A.leaf y)
  have eq:Z (w:ℂ)=y:=(ag w).symm.trans (congrArg Subtype.val hw)
  have cap:H (w:ℂ)∈closure (H '' complexUnitDisk):=subset_closure (mem_image_of_mem H w.property)
  rw [full] at cap
  have lev:(H (w:ℂ)).re=inner ℝ y n:=(hgt _ w.property).trans (congrArg (fun z=>inner ℝ z n) eq)
  change (H (w:ℂ)).re∈Icc _ _ at cap
  rw [lev] at cap
  have mid:inner ℝ y n∈Ioo (inner ℝ u n) (inner ℝ v n):=⟨cap.1.lt_of_ne (fun e=>gap (e ▸ fu)),cap.2.lt_of_ne (fun e=>gap (e.symm ▸ fv))⟩
  refine ⟨u,su,v,sv,fu,fv,mid,miss,?_⟩
  intro c fc e fe T d dp
  obtain ⟨t₁,h₁,q,qr,qc,cq⟩:=contacts c fc (σ*T) (d/2) (half_pos dp)
  obtain ⟨t₂,h₂,r,rr,re,cr⟩:=contacts e fe 0 (d/2) (half_pos dp)
  obtain ⟨p,b,lq,lr,diff⟩:=pairs _ _ cq _ _ cr
  refine ⟨σ*(t₁-t₂),?_,q,qr,r,rr,qc,re,p,b,lq,lr,diff⟩
  rcases sign with rfl|rfl
  · simp only [one_mul] at h₁ ⊢
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h₁).1,(abs_lt.mp h₂).2],by linarith [(abs_lt.mp h₁).2,(abs_lt.mp h₂).1]⟩
  · simp only [neg_one_mul] at h₁ ⊢
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h₁).2,(abs_lt.mp h₂).1],by linarith [(abs_lt.mp h₁).1,(abs_lt.mp h₂).2]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_unreferenced_material_end_companion_differences_between_any_two_faces_of_a_bounded_nonflat_leaf_of_any_unmarked_blowdown_are_dense_in_the_entire_real_line
