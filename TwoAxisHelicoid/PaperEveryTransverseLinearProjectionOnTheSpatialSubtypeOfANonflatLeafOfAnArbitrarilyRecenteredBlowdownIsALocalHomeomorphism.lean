import TwoAxisHelicoid.PaperTheActualIntrinsicLeafOfEveryNonflatArbitrarilyRecenteredEndIsEmbeddedInItsTranslatedCoordinatesAndEveryTransverseRelativeProjectionIsALocalHomeomorphism
import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralHarmonicCharts
noncomputable section
namespace TwoAxisHelicoid.Paper.RecenteredEndLimit
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- Projection on the physical leaf with its usual subspace topology. -/
theorem transverse_projection_is_local_homeomorph_on_spatial_leaf
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n x:E3}
    (flat:D.flatPlane n 0)(xr:x∈D.L\D.P)(nf:¬D.flatPlane n (inner ℝ x n))
    (P:E3→L[ℝ]ℂ)(V:Set (D.leaf x))
    (kernel:∀q∈V,∀v∈D.tangentPlane q.val,P (coordinateToEuclidean v)=0→v=0):
    IsLocalHomeomorphOn (fun q:D.leaf x=>P q.val) V:=by
  have reg:x+D.center∈D.raw.L\D.raw.P:=xr
  let A:=D.raw.atlas
  let _:=A.intrinsicLeafTopology reg
  let M:=IntrinsicBlowdownLeaf A (x+D.center)
  let X:=fun q:M=>q.position-D.center
  obtain ⟨emb,ran,loc⟩:=D.on_every_nonflat_leaf_the_actual_intrinsic_position_minus_the_chosen_center_is_an_embedding_onto_the_relative_leaf_and_each_transverse_projection_is_a_local_homeomorphism flat xr nf
  let j:D.leaf x→M:=fun q=>⟨q.val+D.center,q.property⟩
  have eq(q:D.leaf x):X (j q)=q.val:=add_sub_cancel_right _ _
  let k:M→D.leaf x:=fun v=>⟨X v,ran ▸ mem_range_self (f:=X) v⟩
  have cj:Continuous j:=emb.continuous_iff.mpr (by
    change Continuous (X ∘ j)
    rw [show X ∘ j=Subtype.val from funext eq]
    exact continuous_subtype_val)
  let e:(D.leaf x)≃ₜM:=
    { toFun:=j
      invFun:=k
      left_inv:=fun q=>Subtype.ext (eq q)
      right_inv:=fun v=>IntrinsicBlowdownLeaf.ext (sub_add_cancel v.position D.center)
      continuous_toFun:=cj
      continuous_invFun:=Continuous.subtype_mk emb.continuous _ }
  have onRange:=loc P (j '' V) (by
    rintro _ ⟨q,qv,rfl⟩
    change ∀v∈D.tangentPlane (X (j q)),P (coordinateToEuclidean v)=0→v=0
    rw [eq];exact kernel _ qv)
  have comp:=onRange.comp (e.isLocalHomeomorph.isLocalHomeomorphOn (s:=V)) (fun q qv=>mem_image_of_mem j qv)
  have agree:(P ∘ X) ∘ e=(fun q:(D.leaf x)=>P q.val):=funext fun q=>congrArg P (eq q)
  exact agree ▸ comp
end TwoAxisHelicoid.Paper.RecenteredEndLimit
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.transverse_projection_is_local_homeomorph_on_spatial_leaf
