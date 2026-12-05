import TwoAxisHelicoid.ComplexExteriorConnected
import TwoAxisHelicoid.PaperArbitraryPointwiseChosenControlledLiftsGlueIntoOneOriginalMaterialFamily

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Bornology
open scoped Topology

/-- A section of a local homeomorphism contains a neighborhood of every
interior projected point, even when the section is given on a closed set. -/
theorem an_interior_point_of_a_continuous_projection_section_has_an_open_neighborhood_in_its_image
    {M:Type*}[TopologicalSpace M](P:M→ℂ)(cp:Continuous P){D:Set ℂ}
    (f:C(D,M))(sectionEq:∀w:D,P (f w)=w.val){z:D}(zin:z.val∈interior D)
    {U:Set M}(loc:IsLocalHomeomorphOn P U)(good:f z∈U):
    f z∈interior (range f) := by
  obtain ⟨e,here,same⟩:=loc _ good
  have nb:{w:D|f w∈e.source}∈𝓝 z:=f.continuous.continuousAt (e.open_source.mem_nhds here)
  rw [nhds_subtype_eq_comap] at nb
  obtain ⟨W,wz,sub⟩:=Filter.mem_comap.mp nb
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [e.open_source.mem_nhds here,cp.continuousAt (show W∈𝓝 (P (f z)) by rw [sectionEq];exact wz),
    cp.continuousAt (show D∈𝓝 (P (f z)) by rw [sectionEq];exact mem_interior_iff_mem_nhds.mp zin)] with q eq pw pd
  let w:D:=⟨P q,pd⟩
  have fe:f w∈e.source:=sub (show w.val∈W from pw)
  exact ⟨w,e.injOn fe eq (by rw [←same,sectionEq])⟩

/-- A topological plane with a continuous section over a full closed exterior,
open along its strict exterior, has proper projection on the whole plane. -/
theorem on_a_topological_plane_one_open_exterior_projection_section_forces_global_properness
    {M:Type*}[TopologicalSpace M][T2Space M](h:ℂ≃ₜ M)(P:M→ℂ)(cp:Continuous P)
    {R:ℝ}(f:C({w:ℂ|R≤‖w‖},M))(sectionEq:∀w,P (f w)=w.val)
    (opens:∀w,R<‖w.val‖ → f w∈interior (range f)):
    IsProperMap P := by
  let D:={w:ℂ|R≤‖w‖}
  have dc:IsClosed D:=isClosed_le continuous_const continuous_norm
  have fp:IsProperMap f:=isProperMap_of_comp_of_t2 f.continuous cp
    (by rw [show P ∘ f=Subtype.val from funext sectionEq];exact dc.isClosedEmbedding_subtypeVal.isProperMap)
  let A:=range f
  have ac:IsClosed A:=by simpa only [image_univ] using fp.isClosedMap univ isClosed_univ
  have edge:IsCompact {w:D|‖w.val‖=R}:=by
    have eq:{w:D|‖w.val‖=R}=Subtype.val ⁻¹' sphere (0:ℂ) R:=by ext; simp only [mem_ofPred_eq,mem_preimage,mem_sphere,dist_zero_right]
    rw [eq];exact dc.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_sphere _ _)
  obtain ⟨B,bound⟩:=((edge.image (h.symm.continuous.comp f.continuous)).isBounded).exists_norm_le
  let T:=h '' {w:ℂ|max B 0<‖w‖}
  have conn:IsPreconnected T:=(complex_norm_exterior_isPreconnected (le_max_right B 0)).image h h.continuous.continuousOn
  have cover:T⊆interior A ∪ Aᶜ:=by
    rintro q ⟨z,far,rfl⟩
    by_cases qa:h z∈A
    · left
      obtain ⟨w,eq⟩:=qa
      rw [←eq]
      apply opens
      refine lt_of_le_of_ne w.2 ?_
      intro crit
      have small:=bound _ (show h.symm (f w)∈(h.symm ∘ f) '' {w:D|‖w.val‖=R} from ⟨w,crit.symm,rfl⟩)
      rw [eq,h.symm_apply_apply] at small
      exact far.not_ge (small.trans (le_max_left _ _))
    · exact Or.inr qa
  have core:IsCompact (h '' closedBall 0 (max B 0)):=(isCompact_closedBall _ _).image h.continuous
  obtain ⟨C,cb⟩:=(core.image cp).isBounded.exists_norm_le
  let d:=max (max C R) 0 + 1
  have dp:0<d:=by dsimp [d];linarith [le_max_right (max C R) 0]
  have cd:C<d:=by dsimp [d];linarith [le_max_left C R,le_max_left (max C R) 0]
  have rd:R<d:=by dsimp [d];linarith [le_max_right C R,le_max_left (max C R) 0]
  let w:D:=⟨(d:ℂ),by change R≤‖(d:ℂ)‖;simpa only [Complex.norm_real,Real.norm_of_nonneg dp.le] using rd.le⟩
  have outer:max B 0<‖h.symm (f w)‖:=by
    by_contra! bad
    have inside:h.symm (f w)∈closedBall 0 (max B 0):=by simpa only [mem_closedBall,dist_zero_right] using bad
    have too:=cb _ (show P (f w)∈P '' (h '' closedBall 0 (max B 0)) from ⟨_,⟨_,inside,h.apply_symm_apply _⟩,rfl⟩)
    rw [sectionEq] at too
    exact cd.not_ge (by simpa only [w,Complex.norm_real,Real.norm_of_nonneg dp.le] using too)
  have whole:T⊆A:=by
    rcases conn.subset_or_subset isOpen_interior ac.isOpen_compl (disjoint_left.mpr (fun x hx out=>out (interior_subset hx))) cover with yes|no
    · exact yes.trans interior_subset
    · exact False.elim (no (show f w∈T from ⟨_,outer,h.apply_symm_apply _⟩) (mem_range_self w))
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨cp,?_⟩
  intro K compact
  have bounded:=dc.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage compact
  apply (core.union (bounded.image f.continuous)).of_isClosed_subset (compact.isClosed.preimage cp)
  intro q qk
  by_cases small:‖h.symm q‖≤ max B 0
  · exact Or.inl ⟨_,by simpa only [mem_closedBall,dist_zero_right] using small,h.apply_symm_apply _⟩
  · obtain ⟨v,eq⟩:=whole (show q∈T from ⟨_,lt_of_not_ge small,h.apply_symm_apply _⟩)
    exact Or.inr ⟨v,show v.val∈K from by rw [←sectionEq,eq];exact qk,eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_interior_point_of_a_continuous_projection_section_has_an_open_neighborhood_in_its_image
#print axioms TwoAxisHelicoid.Paper.on_a_topological_plane_one_open_exterior_projection_section_forces_global_properness
