import TwoAxisHelicoid.PaperSparseExactSphereCountsOnUncountablyManyParallelPlanesFillTheSpecifiedOriginalEnd
import TwoAxisHelicoid.PaperRawDirichletParameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- A vanishing complex height differential makes its physical unit
direction one of the two unit normals of the material tangent plane. -/
theorem a_zero_of_a_true_holomorphic_height_differential_is_a_tangency_to_its_physical_plane
    {H:ℂ→ℂ}{X:ℂ→E3}{z:ℂ}{N m:E3}(unit:‖m‖=1)(nu:‖N‖=1)
    (hd:DifferentiableAt ℂ H z)(xd:DifferentiableAt ℝ X z)(inj:Injective (fderiv ℝ X z))
    (phys:∀ᶠ w in 𝓝 z,(H w).re=inner ℝ m (X w))
    (orth:∀v:ℂ,inner ℝ (fderiv ℝ X z v) N=0)(zero:deriv H z=0):
    N=m ∨ N= -m:=by
  apply regular_plane_unit_normal_choices inj unit nu _ orth
  have rho:=reCLM.hasFDerivAt.comp z (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have pr:=((innerSL ℝ m).hasFDerivAt.comp z xd.hasFDerivAt).congr_of_eventuallyEq phys
  intro v
  have part: (v*deriv H z).re=inner ℝ m (fderiv ℝ X z v):=congrArg (fun T:ℂ→L[ℝ]ℝ=>T v) (rho.unique pr)
  rw [real_inner_comm,←part,zero,mul_zero,zero_re]

/-- At a single specified real height, regularity only on the open end
suffices. Recurrent exact fibers then force arbitrarily many whole
components on every sufficiently large exact spatial sphere. -/
theorem one_recurrent_complex_height_with_no_exterior_branch_point_forces_diverging_exact_sphere_counts
    {M:Type*}[TopologicalSpace M](X:M→E3)(proper:IsProperMap X)(h:M→ℝ)(ch:Continuous h)
    {Ω:Set ℂ}(op:IsOpen Ω)(F:ℂ→ℂ)(an:AnalyticOnNhd ℂ F Ω)
    (i:Ω→M)(ei:IsOpenEmbedding i){D:ℝ}(outer:∀p:M,D<‖X p‖→p∈range i)
    (realq:∀z:Ω,(F z).re=h (i z))(c y:ℝ)(regular:∀z:Ω,h (i z)=c→deriv F z≠0)
    (samples:∀R:ℝ,{z:Ω|R<‖X (i z)‖ ∧ F z=(c:ℂ)+I*(y:ℂ)}.Infinite)
    (n:ℕ):
    let T:=h ⁻¹' {c}
    ∀ᶠ R:ℝ in atTop,(n:ℕ∞)<(connectedComponent '' {p:T|‖X p.val‖=R}).encard:=by
  classical
  let _ : Nonempty Ω:=⟨(samples 0).nonempty.choose⟩
  let u(z:Ω):=h (i z)
  let v(z:Ω):=(F z).im
  let e:=op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:Ω→ℂ)
  have loc(p:u ⁻¹' {c}):IsLocalHomeomorphOn (fun q=>(u q,v q)) {p.val}:=by
    let z:=p.val
    have eql:(intrinsicComplexHeightPair u v 1) ∘ e.symm=ᶠ[𝓝 (z:ℂ)] F:=by
      filter_upwards [op.mem_nhds z.property] with w hw
      have back:(e.symm w:ℂ)=w:=op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_right_inv (Subtype.val:Ω→ℂ) ⟨⟨w,hw⟩,rfl⟩
      change ((h (i (e.symm w)):ℝ):ℂ)+I*(((1:ℝ)*(F (e.symm w)).im:ℝ):ℂ)=F w
      rw [←realq,back,one_mul,mul_comm I,re_add_im]
    exact nonramified_signed_height_pair_is_local_coordinate u v z e (mem_univ _) 1 (Or.inl rfl)
      ((an z z.property).congr eql.symm) (eql.deriv_eq.trans_ne (regular z p.property))
  let L:=h ⁻¹' {c}
  let A:=u ⁻¹' {c}
  let f:A→L:=L.restrictPreimage i
  have ef:IsOpenEmbedding f:=ei.restrictPreimage L
  let Xl:=fun q:L=>X q.val
  have px:IsProperMap Xl:=proper.comp (isClosed_singleton.preimage ch).isClosedEmbedding_subtypeVal.isProperMap
  have covers(p:L)(room:D<‖Xl p‖):p∈range f:=by
    obtain ⟨z,hz⟩:=outer p.val room
    exact ⟨⟨z,show h (i z)=c from (congrArg h hz).trans p.property⟩,Subtype.ext hz⟩
  have opA(p:A):IsOpen (connectedComponent p):=by
    apply (regular_component_locally_path_connected p ?_).1
    intro q _
    obtain ⟨b,src,_⟩:=pair_coordinates_restrict_to_level u v q (loc q)
    exact ⟨b,src⟩
  let val:ℂ:=(c:ℂ)+I*(y:ℂ)
  let mark:Set A:={p|F p.val=val}
  have many(R:ℝ):(connectedComponent '' {p:A|p∈mark ∧ R<‖Xl (f p)‖}).Infinite:=by
    let V:Set A:={p|p∈mark ∧ R<‖Xl (f p)‖}
    have inf:V.Infinite:=by
      apply Set.Infinite.of_image (f:=Subtype.val)
      apply (samples R).mono
      rintro z ⟨far,hit⟩
      have level:u z=c:=by rw [show u z=(F z).re from (realq _).symm,hit];simp
      exact ⟨⟨z,level⟩,⟨hit,far⟩,rfl⟩
    apply inf.image
    intro p mp q mq same
    have qc:q∈connectedComponent p:=same.symm ▸ mem_connectedComponent
    have inv:=(real_conjugate_embeds_regular_component u v p (fun z _=>loc z)).1.injective
    apply congrArg Subtype.val (inv (a₁:=⟨p,mem_connectedComponent⟩) (a₂:=⟨q,qc⟩) ?_)
    exact congrArg im (mp.1.trans mq.1.symm)
  apply an_infinite_family_of_whole_proper_plane_lines_forces_diverging_exact_sphere_component_counts Xl _ n
  apply (infinitely_many_marked_components_in_an_open_end_give_infinitely_many_whole_components_outside_each_ball
    f ef Xl px covers opA mark many 0).mono
  rintro C ⟨p,_,eq,im,_⟩
  let _ : ConnectedSpace (connectedComponent p):=isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨k⟩:=open_real_coordinate_gives_real_line (real_conjugate_embeds_regular_component u v p (fun z _=>loc z)).1
  let tr:=k.trans ((ef.isEmbedding.homeomorphImage (connectedComponent p)).trans (Homeomorph.setCongr im.symm))
  have cc:IsClosed C:=eq ▸ isClosed_connectedComponent
  exact ⟨f p,eq,tr,(px.comp cc.isClosedEmbedding_subtypeVal.isProperMap).comp tr.isClosedEmbedding.isProperMap⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_zero_of_a_true_holomorphic_height_differential_is_a_tangency_to_its_physical_plane
#print axioms TwoAxisHelicoid.Paper.one_recurrent_complex_height_with_no_exterior_branch_point_forces_diverging_exact_sphere_counts

