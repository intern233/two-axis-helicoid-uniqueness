import TwoAxisHelicoid.PaperEveryFiniteConjugateWindowOfAProperUnboundedPhysicalMinimalHalfspaceLeafRevisitsACompactSetAvoidingAnyFiniteSetOfFacePoles
import TwoAxisHelicoid.PaperEveryActualSingleLeafThroughANonflatHeightHasAGlobalEmbeddedHarmonicConformalUnitDiskParameter
import TwoAxisHelicoid.PaperAnyFlatCentralPlaneOfAnArbitraryPuncturedTorusBlowdownContainsAtMostTwoNonzeroSingularities
import TwoAxisHelicoid.PaperTheFlatPlaneHeightsOfEveryUnmarkedOriginalBlowdownFormAClosedSetAndCaptureEachLimitOfNearbyAffinePlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace ContDiff BigOperators

private theorem joint_halfspace_contact_from_compact_windows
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

/-- A leaf with height unbounded above selects the greatest actual
parallel plane. Its analytic height realizes the full closed half-plane
in the closure, with dense finite conjugate contacts at regular spatial
points of the selected face. -/
theorem any_nonflat_actual_leaf_unbounded_above_has_a_highest_genuine_plane_and_dense_finite_joint_contacts_at_regular_points_of_that_plane
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}(central:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S)(gap:¬IsFlatBlowdownPlane A n (inner ℝ y n))
    (unbounded:∀T:ℝ,∃z∈A.leaf y,T< inner ℝ z n):
    ∃c:ℝ,0≤c ∧ c< inner ℝ y n ∧ IsFlatBlowdownPlane A n c ∧ (∀d:ℝ,IsFlatBlowdownPlane A n d → d≤c) ∧
      (∀z∈A.leaf y,c< inner ℝ z n) ∧
      ∃(j:RiemannUnitDisk≃ₜ(A.leaf y))(Z:ℂ→E3)(H:ℂ→ℂ),(∀w,(j w:E3)=Z (w:ℂ)) ∧
        (∀z∈complexUnitDisk,HarmonicAt Z z ∧
          (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z)) ∧
        AnalyticOnNhd ℂ H complexUnitDisk ∧ (∀z∈complexUnitDisk,(H z).re=inner ℝ (Z z) n) ∧
        closure (H '' complexUnitDisk)=Complex.re ⁻¹' Ici c ∧
        ∀b:ℝ,∀d>0,∃b':ℝ,|b'-b|<d ∧ ∃q∈L \ S,inner ℝ q n=c ∧
          (q,(⟨c,b'⟩:ℂ))∈closure ((fun z=>(Z z,H z)) '' complexUnitDisk):=by
  classical
  let T:Set ℝ:={d|IsFlatBlowdownPlane A n d}
  have zero:(0:ℝ)∈T:=central
  have bound:inner ℝ y n∈upperBounds T:=by
    intro d fd
    by_contra! dy
    rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s finer sh A blow regular hits outside fd yr dy.ne with above|below
    · exact (dy.not_gt (above y (A.mem_leaf_self y))).elim
    · obtain ⟨z,zl,zd⟩:=unbounded d
      exact (zd.not_gt (below z zl)).elim
  let c:=sSup T
  have bdd:BddAbove T:=⟨_,bound⟩
  have fc:IsFlatBlowdownPlane A n c:=(the_heights_of_the_actual_flat_planes_of_a_true_original_blowdown_form_a_closed_subset_of_the_real_line s finer sh A blow regular hits outside central.1).csSup_mem ⟨0,zero⟩ bdd
  have cy:c< inner ℝ y n:=(csSup_le ⟨0,zero⟩ bound).lt_of_ne (fun e=>gap (e ▸ fc))
  have lower:0≤c:=le_csSup bdd zero
  have top(d:ℝ)(fd:IsFlatBlowdownPlane A n d):d≤c:=le_csSup bdd fd
  have pos:∀z∈A.leaf y,c< inner ℝ z n:=by
    rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s finer sh A blow regular hits outside fc yr cy.ne' with good|bad
    · exact good
    · exact (cy.not_gt (bad y (A.mem_leaf_self y))).elim
  obtain ⟨N,nc,unit,orth⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  let U:={z:E3|c< inner ℝ z n}
  have uo:IsOpen U:=isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have ns(z:E3)(zz:z∈U):z∉S:=by
    intro sz
    by_cases zn:z=0
    · change c< inner ℝ z n at zz
      rw [zn,inner_zero_left] at zz
      exact zz.not_ge lower
    exact zz.not_ge (top _ (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s finer sh A blow regular hits outside A.closedL central _ sz zn))
  have nd(z:E3)(zz:z∈L∩U):¬HasDoubleNormalSheets s N a l S L z:=fun d=>zz.2.not_ge (top _ (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet s finer sh A blow regular hits outside nc unit orth central d))
  have cl:=single_sheet_leaf_closed_in_regular_open_set finer A regular hits outside nc unit orth uo ns nd (show y∈L∩U from ⟨yr.1,cy⟩)
  have closed(z:E3)(zc:z∈closure (A.leaf y))(zy:c< inner ℝ z n):z∈A.leaf y:=(cl ▸ (show z∈closure (A.leaf y)∩U from ⟨zc,zy⟩)).1
  obtain ⟨j,Z,ag,geo⟩:=every_leaf_through_a_nonflat_height_of_an_arbitrary_original_blowdown_is_an_embedded_harmonic_conformal_unit_disk_in_three_space s finer sh A blow regular hits outside central yr gap
  obtain ⟨H,an,hgt,full⟩:=every_relatively_closed_physical_minimal_halfspace_disk_has_an_analytic_height_with_its_entire_closed_complex_halfplane j ag geo central.1 pos closed
  refine ⟨c,lower,cy,fc,top,pos,j,Z,H,ag,geo,an,hgt,full,?_⟩
  let F:=S∩{x:E3|inner ℝ x n=c}
  have fin:F.Finite:=by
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
  let P:=insert (c • n) fin.toFinset
  have sites(p:E3)(hp:p∈P):inner ℝ p n=c:=by
    rcases Finset.mem_insert.mp hp with rfl|hp
    · rw [real_inner_smul_left,real_inner_self_eq_norm_sq,central.1];ring
    · exact (fin.mem_toFinset.mp hp).2
  have windows:=joint_halfspace_contact_from_compact_windows hgt (fun v d dp=>
    every_finite_conjugate_face_window_of_a_relatively_closed_physical_minimal_halfspace_disk_revisits_a_compact_set_avoiding_all_prescribed_face_poles
       j ag geo central.1 pos closed an hgt full v P ⟨_,Finset.mem_insert_self _ _⟩ sites dp)
  intro b d dp
  obtain ⟨b',hb,q,off,hq,contact⟩:=windows b d dp
  have lands:((fun z=>(Z z,H z)) '' complexUnitDisk)⊆Prod.fst ⁻¹' L:=by
    rintro _ ⟨z,hz,rfl⟩
    change Z z∈L
    exact (A.leaf_subset_regular yr ((ag ⟨z,hz⟩) ▸ (j ⟨z,hz⟩).property)).1
  have support:q∈L:=(closure_minimal lands (A.closedL.preimage continuous_fst)) contact
  exact ⟨b',hb,q,⟨support,fun qs=>off (Finset.mem_insert_of_mem (fin.mem_toFinset.mpr ⟨qs,hq⟩))⟩,hq,contact⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_nonflat_actual_leaf_unbounded_above_has_a_highest_genuine_plane_and_dense_finite_joint_contacts_at_regular_points_of_that_plane
