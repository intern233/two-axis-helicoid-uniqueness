import TwoAxisHelicoid.PaperConnectedPositiveSheetsOfAProperLocallyInvertibleProjectionAreGloballySingleValued
import TwoAxisHelicoid.PaperLogProjectionDiskDistortion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

/-- The closed half-plane parameter of an embedded upper end branch has a
one-to-one horizontal projection on its interior whenever the projection
is proper on the closure and its differential is nonsingular inside. -/
theorem a_proper_regular_horizontal_halfplane_projection_is_univalent_if_its_physical_height_is_the_real_part
    (F:ℂ→ℂ)(B:ℝ)(proper:IsProperMap (fun w:{w:ℂ|B≤w.re}=>F w.val))
    (embed:InjOn (fun w:ℂ=>(F w,w.re)) {w:ℂ|B≤w.re})
    (smooth:∀w:ℂ,B<w.re → ContDiffAt ℝ ∞ F w)(di:∀w:ℂ,B<w.re → Injective (fderiv ℝ F w)):
    InjOn F {w:ℂ|B<w.re}:=by
  let V:={w:ℂ|B≤w.re}
  let _:Nonempty V:=⟨⟨(B:ℂ),show B≤B from le_rfl⟩⟩
  let U:Set V:={w|B<w.val.re}
  let Ω:={w:ℂ|B<w.re}
  have oo:IsOpen Ω:=isOpen_lt continuous_const Complex.continuous_re
  have ou:IsOpen U:=oo.preimage continuous_subtype_val
  let incl:U≃ₜΩ:=
    { toFun:=fun q=>⟨q.val.val,q.property⟩
      invFun:=fun q=>⟨⟨q.val,(show B<q.val.re from q.property).le⟩,q.property⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl
      continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have emb:Topology.IsOpenEmbedding (U.domRestrict (Subtype.val:V→ℂ)):=oo.isOpenEmbedding_subtypeVal.comp incl.isOpenEmbedding
  have insel:InjOn (Subtype.val:V→ℂ) U:=Subtype.val_injective.injOn
  let e:=OpenPartialHomeomorph.ofContinuousOpenRestrict insel.toPartialEquiv continuous_subtype_val.continuousOn emb.isOpenMap ou
  have locVal:IsLocalHomeomorphOn (Subtype.val:V→ℂ) U:=IsLocalHomeomorphOn.mk _ _ (fun p hp=>⟨e,hp,fun _ _=>rfl⟩)
  have locF:IsLocalHomeomorphOn F Ω:=IsLocalHomeomorphOn.mk _ _ (by
    intro w hw
    let D:=fderiv ℝ F w
    let L:ℂ≃L[ℝ]ℂ:=(LinearEquiv.ofBijective D.toLinearMap ⟨di w hw,LinearMap.surjective_of_injective (f:=D.toLinearMap) (di w hw)⟩).toContinuousLinearEquiv
    have df:HasStrictFDerivAt F (L:ℂ→L[ℝ]ℂ) w:=(smooth w hw).hasStrictFDerivAt (by simp)
    exact ⟨df.toOpenPartialHomeomorph F,df.mem_toOpenPartialHomeomorph_source,fun _ _=>rfl⟩)
  have ωsome:Ω.Nonempty:=⟨((B+1:ℝ):ℂ),show B<B+1 by linarith⟩
  let _:ConnectedSpace Ω:=isConnected_iff_connectedSpace.mp ((convex_halfSpace_re_gt B).isConnected ωsome)
  let _:ConnectedSpace U:=incl.symm.surjective.connectedSpace incl.symm.continuous
  have j:=a_connected_positive_height_region_of_an_embedded_proper_projection_is_a_single_ordered_sheet
    (fun w:V=>F w.val) (fun w:V=>w.val.re) (B:=B) proper (Complex.continuous_re.comp continuous_subtype_val)
    (fun v w eq=>Subtype.ext (embed v.property w.property eq)) (locF.comp locVal (fun p h=>h))
    (isPreconnected_iff_preconnectedSpace.mpr (inferInstance:PreconnectedSpace U))
  intro v hv w hw eq
  exact congrArg Subtype.val (j (x₁:=⟨v,(show B<v.re from hv).le⟩) hv (x₂:=⟨w,(show B<w.re from hw).le⟩) hw eq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_proper_regular_horizontal_halfplane_projection_is_univalent_if_its_physical_height_is_the_real_part
