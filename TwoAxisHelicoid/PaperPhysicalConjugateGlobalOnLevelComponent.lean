import TwoAxisHelicoid.PaperGlobalRealLevelCoordinate
import TwoAxisHelicoid.RegularHeightComponentObstruction
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Filter Metric
open scoped Topology

/-- In local coordinates (u,v) a true u-level has the other function v
as its local chart on the entire physical level subspace. -/
theorem pair_coordinates_restrict_to_level {M : Type*} [TopologicalSpace M] (u v : M → ℝ) {c : ℝ}
    (q : u ⁻¹' {c}) (data : IsLocalHomeomorphOn (fun p => (u p,v p)) {q.val}) :
    ∃ a : OpenPartialHomeomorph (u ⁻¹' {c}) ℝ, q∈a.source ∧ ∀ x∈a.source, a x=v x.val := by
  obtain ⟨e,es,eq⟩ := data q.val (mem_singleton _)
  let T : (ℝ×ℝ) ≃ₜ (ℝ×ℝ) := {
    toFun := fun z => (z.1-c,z.2)
    invFun := fun z => (z.1+c,z.2)
    left_inv := fun z => Prod.ext (sub_add_cancel _ _) rfl
    right_inv := fun z => Prod.ext (add_sub_cancel_right _ _) rfl
    continuous_toFun := (continuous_fst.sub continuous_const).prodMk continuous_snd
    continuous_invFun := (continuous_fst.add continuous_const).prodMk continuous_snd }
  let d := e.trans T.toOpenPartialHomeomorph
  have did (y : M) : d y = (u y-c,v y) := congrArg T (congrFun eq y).symm
  have src : q.val∈d.source := ⟨es,mem_univ _⟩
  have line : d.IsImage (u ⁻¹' {c}) ({0} ×ˢ (univ : Set ℝ)) := by
    intro y _
    rw [did]
    change (u y-c=0 ∧ v y∈(univ : Set ℝ)) ↔ u y=c
    simp [sub_eq_zero]
  obtain ⟨a,qs,formula⟩ := line_chart_on_slice q d src line
  exact ⟨a,qs,fun y hy => (formula y hy).trans (congrArg Prod.snd (did y.val))⟩

/-- On each component of a regular level, the actual conjugate height is
a homeomorphism onto an open interval. -/
theorem real_conjugate_embeds_regular_component {M : Type*} [TopologicalSpace M] [T2Space M]
    (u v : M → ℝ) {c : ℝ} (p : u ⁻¹' {c})
    (regular : ∀ q∈connectedComponent p, IsLocalHomeomorphOn (fun z => (u z,v z)) {q.val}) :
    IsOpenEmbedding (fun q : connectedComponent p => v q.val.val) ∧
      Convex ℝ (range (fun q : connectedComponent p => v q.val.val)) := by
  let K := connectedComponent p
  have charts (q : u ⁻¹' {c}) (hq : q∈K) := pair_coordinates_restrict_to_level u v q (regular q hq)
  have all (q : u ⁻¹' {c}) (hq : q∈K) : ∃ e : OpenPartialHomeomorph (u ⁻¹' {c}) ℝ, q∈e.source := by
    obtain ⟨a,as,_⟩ := charts q hq
    exact ⟨a,as⟩
  let U : TopologicalSpace.Opens (u ⁻¹' {c}) := ⟨K,(regular_component_locally_path_connected p all).1⟩
  have ne : Nonempty U := ⟨⟨p,mem_connectedComponent⟩⟩
  let _ : ConnectedSpace K := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  apply true_real_local_coordinate_is_global
  apply IsLocalHomeomorph.mk
  intro q
  obtain ⟨e,es,form⟩ := charts q.val q.property
  let b := e.subtypeRestr (s:=U) ne
  have bs (y : U) : y∈b.source ↔ y.val∈e.source := by
    rw [show b.source=(e.subtypeRestr (s:=U) ne).source from rfl,OpenPartialHomeomorph.subtypeRestr_source]
    rfl
  exact ⟨b,(bs q).mpr es,fun y hy => (form y.val ((bs y).mp hy)).symm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.real_conjugate_embeds_regular_component
