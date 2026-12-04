import TwoAxisHelicoid.PaperSingleLeafPuncturedProperness
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A leaf closed on its strict side and accumulating on the whole support plane
embeds properly in that open halfspace. Every support-plane point persists after
deleting any intrinsically compact set. In punctured ambient space the position
map genuinely fails to be proper. -/
theorem strict_halfspace_embedding_closure_and_properness {Y : Type*} [TopologicalSpace Y]
    {X : Y → E3} (emb : IsEmbedding X) (m : E3) (um : ‖m‖ = 1)
    (pos : ∀ q, 0 < inner ℝ (X q) m)
    (closedSide : ∀ z∈closure (range X), 0 < inner ℝ z m → z∈range X)
    (whole : {z:E3 | inner ℝ z m = 0} ⊆ closure (range X)) :
    let H := {z:E3 | 0 < inner ℝ z m}
    let plane := {z:E3 | inner ℝ z m = 0}
    let nz (q:Y) : X q ≠ 0 := fun eq => by have h := pos q; simp [eq] at h
    closure (range X) = range X ∪ plane ∧
    IsClosedEmbedding (H.codRestrict X pos) ∧ IsProperMap (H.codRestrict X pos) ∧
    (∀ z ∈ plane, ∀ K : Set Y, IsCompact K → z ∈ closure (X '' Kᶜ)) ∧
    ¬ IsProperMap (({v:E3|v≠0} : Set E3).codRestrict X nz) := by
  let H := {z:E3 | 0 < inner ℝ z m}
  let plane := {z:E3 | inner ℝ z m = 0}
  let nz (q:Y) : X q ≠ 0 := fun eq => by have h := pos q; simp [eq] at h
  let lift := H.codRestrict X pos
  let punct := ({v:E3|v≠0} : Set E3).codRestrict X nz
  have nneg : closure (range X) ⊆ {z:E3 | 0 ≤ inner ℝ z m} :=
    closure_minimal (by rintro _ ⟨q,rfl⟩; exact (pos q).le) (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have eqC : closure (range X) = range X ∪ plane := by
    apply Subset.antisymm _ (union_subset subset_closure whole)
    intro z hz
    rcases (show 0 ≤ inner ℝ z m from nneg hz).eq_or_lt with e|h
    · exact Or.inr e.symm
    · exact Or.inl (closedSide z hz h)
  have re : range lift = Subtype.val ⁻¹' closure (range X) := by
    ext z
    constructor
    · rintro ⟨q,rfl⟩
      exact subset_closure (mem_range_self q)
    · intro hc
      obtain ⟨q,hq⟩ := closedSide z hc z.property
      exact ⟨q,Subtype.ext hq⟩
  have ce : IsClosedEmbedding lift := ⟨emb.codRestrict H pos, re ▸ isClosed_closure.preimage continuous_subtype_val⟩
  refine ⟨eqC,ce,ce.isProperMap,?_,?_⟩
  · intro z hz K compact
    have absent : z∉X '' K := by
      rintro ⟨q,_,rfl⟩
      exact (pos q).ne' hz
    have hc := (compact.image emb.continuous).isClosed
    apply _root_.mem_closure_iff.mpr
    intro U op hu
    obtain ⟨v,⟨hv,out⟩,p,hp⟩ := _root_.mem_closure_iff.mp (whole hz) (U∩(X '' K)ᶜ)
      (op.inter hc.isOpen_compl) ⟨hu,absent⟩
    exact ⟨v,hv,p,(fun hk => out ⟨p,hk,hp⟩),hp⟩
  · intro proper
    have cr : IsClosed (range punct) := proper.isClosedMap.isClosed_range
    let K := normalReferencePlane m
    let _ : Nontrivial K := Module.nontrivial_of_finrank_pos (R:=ℝ)
      (by rw [show Module.finrank ℝ K = 2 from normalReferencePlane_finrank um]; decide)
    obtain ⟨w,hw⟩ := exists_ne (0:K)
    have nz' : (w:E3) ≠ 0 := fun e => hw (Subtype.ext e)
    let z : {v:E3|v≠0} := ⟨w,nz'⟩
    have zw : inner ℝ (w:E3) m = 0 := (normalReferencePlane_mem m _).mp w.property
    have inP : z∈closure (range punct) := by
      apply closure_subtype.mpr
      rw [← range_comp]
      exact whole zw
    obtain ⟨q,hq⟩ := cr.closure_eq ▸ inP
    have eq : X q = (w:E3) := congrArg Subtype.val hq
    have h := pos q
    rw [eq,zw] at h
    exact lt_irrefl _ h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.strict_halfspace_embedding_closure_and_properness
