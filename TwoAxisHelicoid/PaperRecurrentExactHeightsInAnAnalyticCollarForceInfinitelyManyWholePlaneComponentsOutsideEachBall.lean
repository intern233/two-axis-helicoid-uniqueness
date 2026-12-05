import TwoAxisHelicoid.PaperAnOpenCollarWithInfinitelyManyMarkedExteriorComponentsHasInfinitelyManyWholeComponentsOutsideEveryPhysicalBall
import TwoAxisHelicoid.PaperRegularRealHeightComponentsSeparateEveryExactComplexFiberOnTheActualAnnulus
import TwoAxisHelicoid.PaperOpenRealCoordinateLineParametrization
import Mathlib.Topology.LocalAtTarget
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- Repeated exact complex heights in an analytic end collar force
infinitely many distinct whole physical plane components for every
regular real height. Each chosen component can lie entirely outside a
prescribed ball and still contain a sample at the exact conjugate value. -/
theorem recurrent_exact_heights_in_a_cofinal_analytic_collar_force_infinitely_many_whole_plane_components
    {M:Type*}[TopologicalSpace M] (X:M→E3)(proper:IsProperMap X)(h:M→ℝ)(ch:Continuous h)
    {r t:ℝ}(rp:0<r)(F:ℂ→ℂ)
    (an:AnalyticOnNhd ℂ F {z:ℂ|r<‖z‖ ∧ ‖z‖<t}):
    let Ω:Set ℂ:={z|r<‖z‖ ∧ ‖z‖<t}
    ∀(i:Ω→M),IsOpenEmbedding i→(∃D:ℝ,∀p:M,D<‖X p‖→p∈range i)→
      (∀z:Ω,(F z).re=h (i z))→(∃z w:Ω,h (i z)≠h (i w))→
      ∃E:Set ℝ,E.Countable ∧ ∀c∉E,∀(y:ℝ)(P:Set Ω),
        (∀R:ℝ,{z:Ω|z∈P ∧ R<‖X (i z)‖ ∧ F z=(c:ℂ)+I*(y:ℂ)}.Infinite)→
        ∀B:ℝ,{C:Set (h ⁻¹' {c})|∃p∈C, (∃z∈P,i z=p.val ∧ F z=(c:ℂ)+I*(y:ℂ)) ∧
          C=connectedComponent p ∧ (∀q∈C,B<‖X q.val‖) ∧
          ∃k:ℝ≃ₜC,IsProperMap (fun a=>X (k a).val.val)}.Infinite:=by
  classical
  intro Ω i ei ⟨D,outer⟩ realq non
  let u(z:Ω):=h (i z)
  let v(z:Ω):=(F z).im
  have op:IsOpen Ω:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let _ : PreconnectedSpace Ω:=isPreconnected_iff_preconnectedSpace.mp (complex_open_annulus_isPreconnected rp.le)
  let _ : Nonempty Ω:=⟨non.choose⟩
  let e:=op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:Ω→ℂ)
  have coords:HasSignedHolomorphicHeightCharts u v:=by
    intro z
    refine ⟨e,1,mem_univ z,Or.inl rfl,?_⟩
    have eql:(intrinsicComplexHeightPair u v 1) ∘ e.symm=ᶠ[𝓝 (z:ℂ)] F:=by
      filter_upwards [op.mem_nhds z.property] with w hw
      have back:(e.symm w:ℂ)=w:=op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_right_inv (Subtype.val:Ω→ℂ) ⟨⟨w,hw⟩,rfl⟩
      change ((h (i (e.symm w)):ℝ):ℂ)+I*(((1:ℝ)*(F (e.symm w)).im:ℝ):ℂ)=F w
      rw [←realq,back,one_mul,mul_comm I,re_add_im]
    exact (an z z.property).congr eql.symm
  obtain ⟨E,count,reg⟩:=coords.countable_critical_values non
  refine ⟨E,count,?_⟩
  intro c ce y P samples B
  let L:=h ⁻¹' {c}
  let A:=u ⁻¹' {c}
  let f:A→L:=L.restrictPreimage i
  have ef:IsOpenEmbedding f:=ei.restrictPreimage L
  let Xl:=fun q:L=>X q.val
  have px:IsProperMap Xl:=proper.comp (isClosed_singleton.preimage ch).isClosedEmbedding_subtypeVal.isProperMap
  have covers(p:L)(room:D<‖Xl p‖):p∈range f:=by
    obtain ⟨z,hz⟩:=outer p.val room
    exact ⟨⟨z,show h (i z)=c from (congrArg h hz).trans p.property⟩,Subtype.ext hz⟩
  have loc(p:A):IsLocalHomeomorphOn (fun q=>(u q,v q)) {p.val}:=reg c ce p.val p.property
  have opA(p:A):IsOpen (connectedComponent p):=by
    apply (regular_component_locally_path_connected p ?_).1
    intro q _
    obtain ⟨b,src,_⟩:=pair_coordinates_restrict_to_level u v q (loc q)
    exact ⟨b,src⟩
  let val:ℂ:=(c:ℂ)+I*(y:ℂ)
  let mark:Set A:={p|p.val∈P ∧ F p.val=val}
  have many(R:ℝ):(connectedComponent '' {p:A|p∈mark ∧ R<‖Xl (f p)‖}).Infinite:=by
    let V:Set A:={p|p∈mark ∧ R<‖Xl (f p)‖}
    have inf:V.Infinite:=by
      apply Set.Infinite.of_image (f:=Subtype.val)
      apply (samples R).mono
      rintro z ⟨zp,far,hit⟩
      have level:u z=c:=by rw [show u z=(F z).re from (realq _).symm,hit];simp
      exact ⟨⟨z,level⟩,⟨⟨zp,hit⟩,far⟩,rfl⟩
    apply inf.image
    intro p mp q mq same
    have qc:q∈connectedComponent p:=same.symm ▸ mem_connectedComponent
    have inv:=(real_conjugate_embeds_regular_component u v p (fun z _=>loc z)).1.injective
    apply congrArg Subtype.val (inv (a₁:=⟨p,mem_connectedComponent⟩) (a₂:=⟨q,qc⟩) ?_)
    exact congrArg im (mp.1.2.trans mq.1.2.symm)
  apply (infinitely_many_marked_components_in_an_open_end_give_infinitely_many_whole_components_outside_each_ball
    f ef Xl px covers opA mark many B).mono
  rintro C ⟨p,markp,eq,im,far⟩
  refine ⟨f p,eq.symm ▸ mem_connectedComponent,⟨p.val,markp.1,rfl,markp.2⟩,eq,far,?_⟩
  let _ : ConnectedSpace (connectedComponent p):=isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨k⟩:=open_real_coordinate_gives_real_line (real_conjugate_embeds_regular_component u v p (fun z _=>loc z)).1
  let e:=k.trans ((ef.isEmbedding.homeomorphImage (connectedComponent p)).trans (Homeomorph.setCongr im.symm))
  have cc:IsClosed C:=eq ▸ isClosed_connectedComponent
  exact ⟨e,(px.comp cc.isClosedEmbedding_subtypeVal.isProperMap).comp e.isClosedEmbedding.isProperMap⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.recurrent_exact_heights_in_a_cofinal_analytic_collar_force_infinitely_many_whole_plane_components

