import TwoAxisHelicoid.ProperPreimageRestriction
import TwoAxisHelicoid.ComponentOrderedProjection

namespace TwoAxisHelicoid
open Set Topology

/-- The actual part of a compact patch above a specified base region. -/
abbrev CompactProjectionDomain {M B : Type*} (K : Set M) (f : M → B) (D : Set B) :=
  {q : K // f q∈D}

def compactProjectionInclusion {M B : Type*} (K : Set M) (f : M → B) (D : Set B) :
    CompactProjectionDomain K f D → M := fun q => q.1.1

theorem compact_projection_inclusion_open {M B : Type*}
    [TopologicalSpace M] [TopologicalSpace B] {K : Set M} {f : M → B} {D : Set B}
    (continuousF : Continuous f) (openD : IsOpen D)
    (edge : ∀ q∈frontier K, f q∉D) :
    IsOpenEmbedding (compactProjectionInclusion K f D) := by
  have embedding : IsEmbedding (compactProjectionInclusion K f D) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have rangeEq : range (compactProjectionInclusion K f D)=K∩f ⁻¹' D := by
    ext q
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p.1.2,p.2⟩
    · rintro ⟨hq,hd⟩
      exact ⟨⟨⟨q,hq⟩,hd⟩,rfl⟩
  have interiorEq : K∩f ⁻¹' D=interior K∩f ⁻¹' D := by
    apply Subset.antisymm
    · intro q hq
      refine ⟨?_,hq.2⟩
      by_contra outside
      exact edge q ⟨subset_closure hq.1,outside⟩ hq.2
    · exact fun q hq => ⟨interior_subset hq.1,hq.2⟩
  refine ⟨embedding,?_⟩
  rw [rangeEq,interiorEq]
  exact isOpen_interior.inter (openD.preimage continuousF)

/-- A compact embedded patch with no boundary above an open base region
has one sheet on each connected component whenever its projection has
no critical point there. Properness and the global ordering argument
are proved here, not provided as geometric assumptions. -/
theorem compact_patch_projection_component_injective {M B : Type*}
    [TopologicalSpace M] [LocallyConnectedSpace M] [TopologicalSpace B] [T2Space B]
    {K : Set M} (compactK : IsCompact K) {f : M → B} {h : M → ℝ} {D : Set B}
    (continuousF : Continuous f) (continuousH : Continuous h) (openD : IsOpen D)
    (edge : ∀ q∈frontier K, f q∉D)
    (localHomeo : IsLocalHomeomorphOn f (K∩f ⁻¹' D))
    (separates : ∀ a∈K, ∀ b∈K, f a=f b → h a=h b → a=b)
    (p : CompactProjectionDomain K f D) :
    InjOn (fun q : CompactProjectionDomain K f D => f q.1.1) (connectedComponent p) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp compactK
  let E := CompactProjectionDomain K f D
  let inclusion := compactProjectionInclusion K f D
  have embedding := compact_projection_inclusion_open continuousF openD edge
  let _ : LocallyConnectedSpace E := embedding.locallyConnectedSpace
  let g : E → D := D.restrictPreimage (fun q : K => f q)
  have proper : IsProperMap g := proper_map_restrict_preimage
    (continuousF.comp continuous_subtype_val).isProperMap D
  have localComposite : IsLocalHomeomorph (f ∘ inclusion) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (localHomeo.comp embedding.isLocalHomeomorph.isLocalHomeomorphOn
        (fun q _ => ⟨q.1.2,q.2⟩))
  have localThroughSubtype : IsLocalHomeomorph ((Subtype.val : D → B) ∘ g) := localComposite
  have localG : IsLocalHomeomorph g := localThroughSubtype.of_comp
    openD.isOpenEmbedding_subtypeVal.isLocalHomeomorph proper.continuous
  have injective := component_ordered_proper_local_homeomorph_injOn proper
    (continuousH.comp embedding.continuous) localG (h:=h ∘ inclusion)
    (fun a b equal same => Subtype.ext (Subtype.ext
      (separates a.1.1 a.1.2 b.1.1 b.1.2 (congrArg Subtype.val equal) same))) p
  intro a ha b hb equal
  exact injective ha hb (Subtype.ext equal)

end TwoAxisHelicoid
