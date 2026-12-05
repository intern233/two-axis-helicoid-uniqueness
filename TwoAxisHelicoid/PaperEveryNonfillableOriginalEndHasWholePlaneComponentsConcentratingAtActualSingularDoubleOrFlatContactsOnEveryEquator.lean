import TwoAxisHelicoid.PaperFinitelyManyCompactPlaneComponentsCannotAccountForConcentrationOfWholePhysicalSectionsAtARegularSingleSheet
import TwoAxisHelicoid.PaperOriginalEveryLevelHasEscapingComponent
import TwoAxisHelicoid.PaperActualWholeCoordinateSectionConcentrationForcesASingularOrDoubleOrEntireAffineLeafContact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Each single actual affine plane has only finitely many compact
whole components, with no restriction on its normal or height. -/
theorem every_affine_physical_plane_has_only_finitely_many_compact_whole_sections
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(m:E3)(unit:‖m‖=1)(c:ℝ):
    let L:={p:M|inner ℝ (p:E3) m=c}
    {C:Set L|C∈range connectedComponent ∧ IsCompact C}.Finite:=by
  classical
  intro L
  let X:=coordinateToEuclidean ∘ s.position
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  obtain ⟨O,slot⟩:=exists_isometry_with_prescribed_third_coordinate m unit
  let F:HelicoidSpatialFrame:=⟨paperRotationCoordinates O,paperRotationCoordinates_inner O,0⟩
  let h(q:s.carrier):=F.homeo (s.position q) 2
  have same(q:s.carrier):h q=inner ℝ (j q:E3) m:=by
    change (0+paperRotationCoordinates O (s.position q)) 2=_
    rw [zero_add];exact slot (X q)
  let T:=h ⁻¹' {c}
  let e:T≃ₜL:=j.subtype (fun q=>by change h q=c ↔ inner ℝ (j q:E3) m=c;rw [same])
  have agree(p:L):e.symm '' connectedComponent p=connectedComponent (e.symm p):=by
    apply (e.symm.continuous.image_connectedComponent_subset p).antisymm
    intro q hq
    have eq:=e.continuous.mapsTo_connectedComponent (e.symm p) hq
    exact ⟨e q,by simpa only [e.apply_symm_apply] using eq,e.symm_apply_apply _⟩
  obtain ⟨Q,family⟩:=(s.every_original_height_has_unbounded_component_and_finite_compact_components F c).2
  apply (Q.finite_toSet.image (fun z=>connectedComponent (e z))).subset
  rintro C ⟨⟨p,rfl⟩,cp⟩
  obtain ⟨q,inQ,cc⟩:=family (e.symm p) (agree p ▸ cp.image e.symm.continuous)
  refine ⟨q,inQ,e.symm.injective.image_injective ?_⟩
  rw [agree,agree,e.symm_apply_apply]
  exact cc.symm

/-- At every generic affine height in every direction, every actual
blowdown of a nonfillable surface has an equatorial concentration of
whole physical section components. At this same point the atlas is
singular, has true double sheets, or its entire leaf is contained in
the prescribed central plane. The original plane may meet the compact
core. -/
theorem every_nonfillable_original_end_has_a_singular_double_or_whole_flat_leaf_contact_of_divergent_whole_plane_component_count_on_each_equator
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (no:letI:=T
      ¬∃U:ChartedSpace ℂ (OnePoint M),letI:=U
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (m:E3)(unit:‖m‖=1):
    ∃E:Set ℝ,E.Countable ∧ ∀c∉E,let Z:={p:M|inner ℝ (p:E3) m=c}
      ∀{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L),
      (l:Filter ℕ)≤atTop→Tendsto a atTop (𝓝 0)→
      (∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
        surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)→
      (∀y∈L,∀V∈𝓝 y,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)→
      (∀y∉L,∃V∈𝓝 y,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)→
      ∃x:E3,‖x‖=1 ∧ inner ℝ x m=0 ∧ x∈L ∧
        (∀V∈𝓝 x,Tendsto (fun i=>(connectedComponent '' {p:Z|‖(p.val:E3)‖=(a i)⁻¹ ∧ a i • (p.val:E3)∈V}).ncard) (l:Filter ℕ) atTop) ∧
        (x∈S ∨ HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l S L x ∨
          ∀y∈A.leaf x,inner ℝ y m=0):=by
  obtain ⟨E,ct,detect⟩:=each_direction_of_a_nonfillable_original_end_has_diverging_whole_plane_component_counts_on_its_own_equator_at_each_blowdown s hs normal hT no m unit
  refine ⟨E,ct,?_⟩
  intro c ce Z a l S L A finer shr reg hits outside
  obtain ⟨x,nx,zero,many⟩:=detect c ce a A.positive shr l finer
  let X:=coordinateToEuclidean ∘ s.position
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have pos(q:s.carrier):(j q:E3)=X q:=rfl
  have supports:x∈L:=by
    by_contra missing
    obtain ⟨V,vn,miss⟩:=outside x missing
    obtain ⟨i,absent,large⟩:=((miss.filter_mono finer).and ((many V vn).eventually_gt_atTop 0)).exists
    have empty:{p:Z|‖(p.val:E3)‖=(a i)⁻¹ ∧ a i • (p.val:E3)∈V}=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have eq:X (j.symm p.val)=(p.val:E3):=(pos _).symm.trans (congrArg Subtype.val (j.apply_symm_apply _))
      apply absent (j.symm p.val)
      change a i • X (j.symm p.val)∈V
      rw [eq];exact hp.2
    change 0<(connectedComponent '' {p:Z|‖(p.val:E3)‖=(a i)⁻¹ ∧ a i • (p.val:E3)∈V}).ncard at large
    rw [empty,image_empty,ncard_empty] at large
    exact (lt_irrefl 0) large
  refine ⟨x,nx,zero,supports,many,?_⟩
  by_cases sx:x∈S
  · exact Or.inl sx
  right
  by_cases dbl:HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l S L x
  · exact Or.inl dbl
  right
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  let H:E3→L[ℝ]ℝ:={
    toFun:=fun v=>inner ℝ v m
    map_add':=fun a b=>inner_add_left _ _ _
    map_smul':=fun r v=>real_inner_smul_left _ _ _
    cont:=continuous_id.inner continuous_const }
  obtain ⟨_,levels⟩:=the_whole_sections_in_each_physical_direction_have_open_components_and_no_high_compact_components s hs m unit
  have flat:=A.a_regular_single_sheet_with_diverging_whole_level_multiplicity_and_finitely_many_compact_components_has_an_entire_constant_height_leaf
    finer ⟨supports,sx⟩ _ nc un orth dbl (reg x sx) hits outside H j (Subtype.val:M→E3) c pos
    (levels c).1 (every_affine_physical_plane_has_only_finitely_many_compact_whole_sections s hs m unit c) many
  exact fun y hy=>(flat y hy).trans zero
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_affine_physical_plane_has_only_finitely_many_compact_whole_sections
#print axioms TwoAxisHelicoid.Paper.every_nonfillable_original_end_has_a_singular_double_or_whole_flat_leaf_contact_of_divergent_whole_plane_component_count_on_each_equator

