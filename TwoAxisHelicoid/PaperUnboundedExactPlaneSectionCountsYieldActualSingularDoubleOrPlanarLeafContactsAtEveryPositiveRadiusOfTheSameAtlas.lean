import TwoAxisHelicoid.PaperWholePlaneComponentsConcentratedOnArbitraryMaterialSpheresStillForceAFlatLeafAtAnySingleRegularContact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Rescaling the observed material radii gives a contact at every
positive physical radius in the same actual atlas. Only the counting
sequence is multiplied by a constant. -/
theorem whole_plane_component_counts_on_every_scaling_sequence_give_singular_double_or_entire_planar_leaf_contacts_at_each_prescribed_radius
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    (H:E3→L[ℝ]ℝ)(c:ℝ):
    let T:={p:M|H (p:E3)=c}
    IsProperMap (fun p:T=>(p.val:E3))→{C:Set T|C∈range connectedComponent ∧ IsCompact C}.Finite→
    (∀(b:ℕ→ℝ),(∀i,0<b i)→Tendsto b atTop (𝓝 0)→∀l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop→
      ∃u:E3,‖u‖=1 ∧ H u=0 ∧ ∀V∈𝓝 u,
        Tendsto (fun i=>(connectedComponent '' {p:T|‖(p.val:E3)‖=(b i)⁻¹ ∧ b i • (p.val:E3)∈V}).ncard) (l:Filter ℕ) atTop)→
    ∀{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L),(l:Filter ℕ)≤atTop→
      Tendsto a atTop (𝓝 0)→
      (∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
        surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)→
      (∀y∈L,∀V∈𝓝 y,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)→
      (∀y∉L,∃V∈𝓝 y,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)→
      ∀ρ:ℝ,0<ρ→∃x:E3,‖x‖=ρ ∧ H x=0 ∧ x∈L ∧ (x∈S ∨
        HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l S L x ∨ ∀y∈A.leaf x,H y=0):=by
  intro T proper finite atUnit a l S L A finer sh reg hits miss ρ positive
  let b(i:ℕ):=ρ⁻¹*a i
  have bp(i:ℕ):0<b i:=mul_pos (inv_pos.mpr positive) (A.positive i)
  have bs:Tendsto b atTop (𝓝 0):=by simpa [b] using (tendsto_const_nhds (x:=ρ⁻¹)).mul sh
  obtain ⟨u,un,uh,focus⟩:=atUnit b bp bs l finer
  let x:=ρ • u
  have nx:‖x‖=ρ:=by rw [show x=ρ • u from rfl,norm_smul,Real.norm_of_nonneg positive.le,un,mul_one]
  have height:H x=0:=by rw [show x=ρ • u from rfl,map_smul,uh,smul_zero]
  let X:=coordinateToEuclidean ∘ s.position
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have pos(q:s.carrier):(j q:E3)=X q:=rfl
  have many(V:Set E3)(vn:V∈𝓝 x):Tendsto (fun i=>(connectedComponent '' {p:T|‖(p.val:E3)‖=(b i)⁻¹ ∧ a i • (p.val:E3)∈V}).ncard) (l:Filter ℕ) atTop:=by
    have ct:Continuous (fun q:E3=>ρ • q):=by fun_prop
    have nv:(fun q:E3=>ρ • q) ⁻¹' V∈𝓝 u:=ct.continuousAt.preimage_mem_nhds vn
    have eq(i:ℕ)(p:T):ρ • (b i • (p.val:E3))=a i • (p.val:E3):=by
      rw [smul_smul,show ρ*b i=a i from by simp [b,positive.ne']]
    simpa only [mem_preimage,eq] using focus _ nv
  have sup:x∈L:=by
    by_contra absent
    obtain ⟨V,vn,off⟩:=miss x absent
    obtain ⟨i,absent,large⟩:=((off.filter_mono finer).and ((many V vn).eventually_gt_atTop 0)).exists
    have empty:{p:T|‖(p.val:E3)‖=(b i)⁻¹ ∧ a i • (p.val:E3)∈V}=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have eq:X (j.symm p.val)=(p.val:E3):=(pos _).symm.trans (congrArg Subtype.val (j.apply_symm_apply _))
      apply absent (j.symm p.val)
      change a i • X (j.symm p.val)∈V
      rw [eq];exact hp.2
    rw [empty,image_empty,ncard_empty] at large
    exact (lt_irrefl 0) large
  refine ⟨x,nx,height,sup,?_⟩
  by_cases sx:x∈S
  · exact Or.inl sx
  right
  by_cases dbl:HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l S L x
  · exact Or.inl dbl
  right
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have flat:=A.a_regular_single_sheet_concentrating_whole_plane_components_from_arbitrary_material_spheres_has_an_entire_constant_height_leaf
    finer ⟨sup,sx⟩ _ nc un orth dbl (reg x sx) hits miss (fun i=>(b i)⁻¹) H j (Subtype.val:M→E3) c pos proper finite many
  exact fun z hz=>(flat z hz).trans height
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.whole_plane_component_counts_on_every_scaling_sequence_give_singular_double_or_entire_planar_leaf_contacts_at_each_prescribed_radius

