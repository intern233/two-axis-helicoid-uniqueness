import TwoAxisHelicoid.PaperEveryFiniteComplexHeightWindowReturnsToACompactPhysicalSetAvoidingAllPrescribedFacePolesOfAnyEmbeddedMinimalDisk
import TwoAxisHelicoid.PaperEachBoundedNonflatLeafOfAnArbitraryOriginalBlowdownHasTheEntireClosedComplexHeightStripBetweenItsTwoGenuineSingularPlanes
import TwoAxisHelicoid.PaperAnyFlatCentralPlaneOfAnArbitraryPuncturedTorusBlowdownContainsAtMostTwoNonzeroSingularities
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace ContDiff BigOperators

private theorem joint_contact_from_compact_windows
    {Z:ℂ→E3}{H:ℂ→ℂ}{n:E3}{c:ℝ}{P:Finset E3}(height:∀z∈complexUnitDisk,(H z).re=inner ℝ (Z z) n)
    (returns:∀v:ℝ,∀d>0,∃K:Set E3,IsCompact K ∧ Disjoint K (P:Set E3) ∧
      ∀η>0,∃z∈complexUnitDisk,|(H z).re-c|<η ∧ |(H z).im-v|<d ∧ Z z∈K):
    ∀v:ℝ,∀d>0,∃v':ℝ,|v'-v|<d ∧ ∃q:E3,q∉P ∧ inner ℝ q n=c ∧
      (q,(⟨c,v'⟩:ℂ))∈closure ((fun z=>(Z z,H z)) '' complexUnitDisk):=by
  intro v d dp
  obtain ⟨C,ck,dis,hit⟩:=returns v (d/2) (half_pos dp)
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep(i:ℕ):0<e i:=by dsimp [e];positivity
  choose z iz axial angle ann using fun i=>hit (e i) (ep i)
  let K:=C ×ˢ Icc (v-d/2) (v+d/2)
  have comp:IsCompact K:=ck.prod isCompact_Icc
  let seq:=fun i=>(Z (z i),(H (z i)).im)
  have member(i:ℕ):seq i∈K:=by
    refine ⟨ann i,?_⟩
    have st:=abs_lt.mp (angle i)
    constructor <;> linarith [st.1,st.2]
  obtain ⟨x,xmem,k,inc,conv⟩:=comp.tendsto_subseq member
  have X:Tendsto (fun i=>Z (z (k i))) atTop (𝓝 x.1):=continuous_fst.continuousAt.tendsto.comp conv
  have V:Tendsto (fun i=>(H (z (k i))).im) atTop (𝓝 x.2):=continuous_snd.continuousAt.tendsto.comp conv
  have near:Tendsto (fun i=>(H (z i)).re) atTop (𝓝 c):=tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _=>dist_nonneg) (fun i=>by simpa only [Real.dist_eq] using (axial i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have sel:=near.comp inc.tendsto_atTop

  have xv:x.2∈Icc (v-d/2) (v+d/2):=xmem.2
  have yc:inner ℝ x.1 n=c:=tendsto_nhds_unique (X.inner tendsto_const_nhds) (sel.congr (fun i=>height _ (iz _)))
  have Hlim:Tendsto (fun i=>H (z (k i))) atTop (𝓝 (⟨c,x.2⟩:ℂ)):=by
    have h₁:=Complex.continuous_ofReal.continuousAt.tendsto.comp sel
    have h₂:=Complex.continuous_ofReal.continuousAt.tendsto.comp V
    have hh:=h₁.add (h₂.mul_const I)
    simpa only [Function.comp_apply,Complex.re_add_im,←Complex.mk_eq_add_mul_I] using hh
  refine ⟨x.2,abs_lt.mpr ⟨by linarith [xv.1],by linarith [xv.2]⟩,x.1,?_,yc,?_⟩
  · exact Set.disjoint_left.mp dis xmem.1
  · exact mem_closure_of_tendsto (X.prodMk_nhds Hlim) (.of_forall fun i=>mem_image_of_mem _ (iz (k i)))

/-- On every finite-height nonflat physical leaf of an arbitrary
raw blowdown, both genuine face planes have regular finite spatial
contacts at a dense set of values of the same global conjugate height. -/
theorem the_regular_spatial_contacts_of_every_bounded_nonflat_leaf_of_an_unmarked_original_blowdown_are_dense_in_both_conjugate_face_lines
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
      ∃(j:RiemannUnitDisk≃ₜ(A.leaf y))(Z:ℂ→E3)(H:ℂ→ℂ),(∀w,(j w:E3)=Z (w:ℂ)) ∧
      (∀z∈complexUnitDisk,HarmonicAt Z z ∧
        (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z)) ∧
      AnalyticOnNhd ℂ H complexUnitDisk ∧ (∀z∈complexUnitDisk,(H z).re=inner ℝ (Z z) n) ∧
      closure (H '' complexUnitDisk)=Complex.re ⁻¹' Icc (inner ℝ u n) (inner ℝ v n) ∧
      ∀c:ℝ,c=inner ℝ u n ∨ c=inner ℝ v n → ∀b:ℝ,∀d>0,∃b':ℝ,|b'-b|<d ∧
        ∃q∈L \ S,inner ℝ q n=c ∧ (q,(⟨c,b'⟩:ℂ))∈closure ((fun z=>(Z z,H z)) '' complexUnitDisk):=by
  classical
  obtain ⟨u,su,v,sv,fu,fv,miss,inside,closed,j,Z,H,ag,geo,an,hgt,full⟩:=
    every_bounded_nonflat_leaf_of_an_arbitrary_original_blowdown_has_the_entire_closed_complex_height_strip_between_its_two_actual_singular_planes s finer sh A blow regular hits outside central yr gap bound
  refine ⟨u,su,v,sv,fu,fv,miss,j,Z,H,ag,geo,an,hgt,full,?_⟩
  intro c face
  let T:=S∩{x:E3|inner ℝ x n=c}
  have ex:T.Nonempty:=by rcases face with rfl|rfl;exact ⟨u,su,rfl⟩;exact ⟨v,sv,rfl⟩
  have fc:IsFlatBlowdownPlane A n c:=by rcases face with rfl|rfl;exact fu;exact fv
  have fin:T.Finite:=by
    by_cases zero:c=0
    · obtain ⟨p,q,cover⟩:=every_flat_central_plane_in_an_arbitrary_original_blowdown_has_at_most_two_nonzero_genuine_singularities s finer sh A blow regular hits outside central
      apply (show ({0,p,q}:Set E3).Finite by simp).subset
      intro x hx
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using cover x hx.1 (hx.2.trans zero)
    · apply Set.Subsingleton.finite
      intro x hx z hz
      by_contra ne
      have chord:=distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them s finer sh A blow regular hits outside fc hx.1 hz.1 hx.2 hz.2 ne
      obtain ⟨a,b,_,_,ab,hit⟩:=chord
      have eq:=congrArg (fun w:E3=>inner ℝ w n) hit
      change inner ℝ (a • x+b • z) n=inner ℝ 0 n at eq
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,show inner ℝ x n=c from hx.2,show inner ℝ z n=c from hz.2,←add_mul,ab,one_mul,inner_zero_left] at eq
      exact zero eq
  let P:=fin.toFinset
  have mem(x:E3):x∈P ↔ x∈T:=fin.mem_toFinset
  have pn:P.Nonempty:=ex.imp (fun x hx=>(mem x).mpr hx)
  have windows:=joint_contact_from_compact_windows hgt (fun v d dp=>
    each_complex_height_window_of_a_relatively_proper_minimal_disk_in_any_finite_slab_revisits_a_compact_set_avoiding_arbitrarily_many_face_poles
      j ag (fun z hz=>⟨(geo z hz).1,(geo z hz).2.1⟩) central.1 inside closed an hgt full c v face P pn (fun p hp=>((mem p).mp hp).2) dp)
  intro b d dp
  obtain ⟨b',hb,q,qp,hq,contact⟩:=windows b d dp
  have lands:((fun z=>(Z z,H z)) '' complexUnitDisk)⊆Prod.fst ⁻¹' L:=by
    rintro _ ⟨z,hz,rfl⟩
    change Z z∈L
    exact (A.leaf_subset_regular yr ((ag ⟨z,hz⟩) ▸ (j ⟨z,hz⟩).property)).1
  have support:q∈L:=(closure_minimal lands (A.closedL.preimage continuous_fst)) contact
  exact ⟨b',hb,q,⟨support,fun qs=>qp ((mem q).mpr ⟨qs,hq⟩)⟩,hq,contact⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_regular_spatial_contacts_of_every_bounded_nonflat_leaf_of_an_unmarked_original_blowdown_are_dense_in_both_conjugate_face_lines
