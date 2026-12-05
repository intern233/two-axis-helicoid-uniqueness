import TwoAxisHelicoid.PaperAPlaneHomeomorphismPreservingABoundedConnectedOpenRegionAndItsRegularAmbientLevelHasAFixedPoint
import TwoAxisHelicoid.HolomorphicPlaneDeckTranslations
import TwoAxisHelicoid.CompactRegularLevelCircle
import TwoAxisHelicoid.RegularBallComponentBoundary
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Bornology Complex
open scoped Topology

private theorem each_component_of_a_compact_locally_euclidean_planar_level_is_an_embedded_jordan_curve
    {P:Set ℂ}(compact:IsCompact P)(charts:∀p:P,∃e:OpenPartialHomeomorph P ℝ,p∈e.source):
    ∀x∈P,∃g:sphere (0:ℂ) 1→ℂ,Topology.IsEmbedding g ∧ range g=connectedComponentIn P x:=by
  let _:CompactSpace P:=isCompact_iff_compactSpace.mp compact
  intro x hx
  let v:P:=⟨x,hx⟩
  obtain ⟨e⟩:=compact_regular_component_is_circle v (fun y _=>charts y) (isClosed_connectedComponent.isCompact)
  let g:=fun z:sphere (0:ℂ) 1=>(((e.symm z):connectedComponent v):ℂ)
  have ge:Topology.IsEmbedding g:=Topology.IsEmbedding.subtypeVal.comp (Topology.IsEmbedding.subtypeVal.comp e.symm.isEmbedding)
  refine ⟨g,ge,?_⟩
  rw [connectedComponentIn_eq_image hx]
  ext z
  constructor
  · rintro ⟨w,rfl⟩;exact ⟨(e.symm w).val,(e.symm w).property,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    refine ⟨e ⟨w,hw⟩,?_⟩
    dsimp only [g];rw [e.symm_apply_apply]

/-- Two points of a fiber would be related by a deck transformation. An exhaustion
level enclosing a compact path between them supplies an invariant bounded component
and hence a fixed point, so that deck transformation is the identity. -/
theorem a_cover_from_the_plane_with_a_proper_fiber_invariant_exhaustion_and_cofinal_regular_levels_is_injective
    {M:Type*}[TopologicalSpace M]{p:ℂ→M}(cover:IsCoveringMap p)
    (h:ℂ→ℝ)(cont:Continuous h)(proper:∀R:ℝ,IsCompact {z:ℂ|h z≤R})
    (inv:∀x y:ℂ,p x=p y→h x=h y)
    (regular:∀B:ℝ,∃R>B,∀q:{z:ℂ|h z=R},∃e:OpenPartialHomeomorph {z:ℂ|h z=R} ℝ,q∈e.source):
    Injective p:=by
  intro x y same
  obtain ⟨e,toY,deck⟩:=plane_cover_deck_transitive cover same
  have height(z:ℂ):h (e z)=h z:=inv _ _ (congrFun deck z)
  let K:=closedBall x (dist y x)
  have ck:IsCompact K:=isCompact_closedBall _ _
  obtain ⟨B,bound⟩:=(ck.image cont).bddAbove
  obtain ⟨R,large,charts⟩:=regular B
  let O:={z:ℂ|h z<R}
  let P:={z:ℂ|h z=R}
  have sub:K⊆O:=fun z hz=>(bound (mem_image_of_mem h hz)).trans_lt large
  have xK:x∈K:=mem_closedBall_self dist_nonneg
  have yK:y∈K:=show dist y x≤dist y x from le_rfl
  let U:=connectedComponentIn O x
  have conn:IsConnected U:=⟨⟨x,mem_connectedComponentIn (sub xK)⟩,isPreconnected_connectedComponentIn⟩
  have op:IsOpen U:=(isOpen_lt cont continuous_const).connectedComponentIn
  have bounded:IsBounded U:=(proper R).isBounded.subset (fun _ hz=>(show _<R from connectedComponentIn_subset O x hz).le)
  have yU:y∈U:=(convex_closedBall x (dist y x)).isPreconnected.subset_connectedComponentIn xK sub yK
  have oe:e '' O=O:=by
    ext z;obtain ⟨w,rfl⟩:=e.surjective z
    rw [e.injective.mem_set_image];change h w<R ↔ h (e w)<R;rw [height]
  have stable:e '' U=U:=by
    change e '' connectedComponentIn O x=connectedComponentIn O x
    rw [e.image_connectedComponentIn (sub xK),oe,toY,connectedComponentIn_eq yU]
  have pe:e '' P=P:=by
    ext z;obtain ⟨w,rfl⟩:=e.surjective z
    rw [e.injective.mem_set_image];change h w=R ↔ h (e w)=R;rw [height]
  have cp:IsCompact P:=(proper R).of_isClosed_subset (isClosed_eq cont continuous_const) (fun _ eq=>(show _=R from eq).le)
  obtain ⟨z,fix⟩:=a_plane_homeomorphism_preserving_a_bounded_connected_domain_with_frontier_in_an_invariant_union_of_jordan_components_has_a_fixed_point
    e op conn bounded stable pe (fun w edge=>component_frontier_lies_on_level cont edge)
    (each_component_of_a_compact_locally_euclidean_planar_level_is_an_embedded_jordan_curve cp charts)
  have iden:(e:ℂ→ℂ)=id:=cover.eq_of_comp_eq e.continuous continuous_id deck z fix
  exact (congrFun iden x).symm.trans toY
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_cover_from_the_plane_with_a_proper_fiber_invariant_exhaustion_and_cofinal_regular_levels_is_injective
