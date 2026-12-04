import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.MetricSpace.ProperSpace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric

/-- An injective compact patch of a local homeomorphism extends to a single
inverse chart on a neighborhood of the entire patch, inside the prescribed tube. -/
theorem compact_patch_has_single_inverse_chart
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {F : X → Y} (hc : Continuous F) {U K : Set X} (ou : IsOpen U)
    (localF : IsLocalHomeomorphOn F U) (hk : IsCompact K) (ku : K ⊆ U)
    (hi : InjOn F K) [Nonempty X] :
    ∃ e : OpenPartialHomeomorph X Y, (e : X → Y) = F ∧ K ⊆ e.source ∧ e.source ⊆ U := by
  let G : Set (X × X) := {p | F p.1 = F p.2 → p.1 = p.2}
  have near : K ×ˢ K ⊆ interior G := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases eq : x = y
    · subst y
      obtain ⟨e,xe,he⟩ := localF x (ku hx)
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [(e.open_source.prod e.open_source).mem_nhds
        (show (x,x) ∈ e.source ×ˢ e.source from ⟨xe,xe⟩)] with p hp
      exact fun eq => e.injOn hp.1 hp.2 (by simpa only [← he] using eq)
    · have neq : F x ≠ F y := fun h => eq (hi hx hy h)
      have op : IsOpen {p : X × X | F p.1 ≠ F p.2} :=
        isOpen_ne_fun (hc.comp continuous_fst) (hc.comp continuous_snd)
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [op.mem_nhds (show (x,y) ∈ {p : X × X | F p.1 ≠ F p.2} from neq)] with p hp
      exact fun h => (hp h).elim
  obtain ⟨u,v,uo,vo,ku',kv,sub⟩ := generalized_tube_lemma hk hk isOpen_interior near
  let W := (u ∩ v) ∩ U
  have wo : IsOpen W := (uo.inter vo).inter ou
  have kw : K ⊆ W := fun x hx => ⟨⟨ku' hx,kv hx⟩,ku hx⟩
  have wu : W ⊆ U := inter_subset_right
  have iw : InjOn F W := by
    intro x hx y hy eq
    exact (show (x,y) ∈ G from interior_subset (sub ⟨hx.1.1,hy.1.2⟩)) eq
  have loc : IsLocalHomeomorph (W.domRestrict F) := by
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    exact localF.comp wo.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn (fun x _ => wu x.2)
  have emb := loc.isOpenEmbedding_of_injective (Set.injOn_iff_injective.mp iw)
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict iw.toPartialEquiv hc.continuousOn emb.isOpenMap wo,
    rfl, kw, wu⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_patch_has_single_inverse_chart
