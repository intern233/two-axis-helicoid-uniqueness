import TwoAxisHelicoid.PaperTrueAxialRotationMovesRegularConformalDisk
import TwoAxisHelicoid.PaperConformalDiskOrientation
import TwoAxisHelicoid.ThirdAxisDiskFixed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ComplexConjugate ContDiff

/-- Transfer the physical Schwarz half-turn to a genuine conformal disk
parameter. Two distinct axial points force the antiholomorphic orientation. -/
theorem equivariant_disk_parameter_for_actual_true_axial_rotation
    {m:E3}(axis:m=e1 ∨ m=e3){D:Set E3}(inv:trueMaterialAxisHalfTurn m '' D=D)
    (j:RiemannUnitDisk≃ₜD)(W:ℂ→E3)(agree:∀w,(j w:E3)=W (w:ℂ))
    (geo:∀z∈complexUnitDisk,HarmonicAt W z ∧
      (inner ℝ (fderiv ℝ W z 1) (fderiv ℝ W z I)=0 ∧ ‖fderiv ℝ W z 1‖=‖fderiv ℝ W z I‖) ∧
      Injective (fderiv ℝ W z))
    {p q:E3}(pd:p∈D)(qd:q∈D)(pf:trueMaterialAxisHalfTurn m p=p)(qf:trueMaterialAxisHalfTurn m q=q)(pq:p≠q):
    ∃F:ℂ→ℂ,MapsTo F complexUnitDisk complexUnitDisk ∧
      (∀z∈complexUnitDisk,F (F z)=z) ∧ AnalyticOnNhd ℂ (F ∘ conj) complexUnitDisk ∧
      (∀z∈complexUnitDisk,W (F z)=trueMaterialAxisHalfTurn m (W z)) ∧
      ∃u∈complexUnitDisk,∃v∈complexUnitDisk,u≠v ∧ W u=p ∧ W v=q ∧ F u=u ∧ F v=v:=by
  classical
  let H:=trueMaterialAxisHalfTurn m
  obtain ⟨_,square,_,_,_⟩:=true_axis_half_turn_acts_on_positions_and_conormal_cross_products axis
  have hm:MapsTo H D D:=fun y hy=>inv ▸ mem_image_of_mem H hy
  let h:D≃ₜD:=
    { toFun:=fun y=>⟨H y,hm y.property⟩
      invFun:=fun y=>⟨H y,hm y.property⟩
      left_inv:=fun y=>Subtype.ext (square y)
      right_inv:=fun y=>Subtype.ext (square y)
      continuous_toFun:=(H.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun:=(H.continuous.comp continuous_subtype_val).subtype_mk _ }
  let k:=j.trans (h.trans j.symm)
  let F:ℂ→ℂ:=fun z=>if hz:z∈complexUnitDisk then (k ⟨z,hz⟩:ℂ) else 0
  have fv(z:RiemannUnitDisk):F (z:ℂ)=(k z:ℂ):=dite_eq_left z.property
  have fm:MapsTo F complexUnitDisk complexUnitDisk:=by
    intro z hz
    exact (fv ⟨z,hz⟩) ▸ (k ⟨z,hz⟩).property
  have je(z:RiemannUnitDisk):j (k z)=h (j z):=j.apply_symm_apply _
  have pos(z:ℂ)(hz:z∈complexUnitDisk):W (F z)=H (W z):=by
    let u:RiemannUnitDisk:=⟨z,hz⟩
    rw [fv u,←agree,je,←agree u]
    rfl
  have wi:InjOn W complexUnitDisk:=by
    intro u hu v hv eq
    have e:j ⟨u,hu⟩=j ⟨v,hv⟩:=Subtype.ext ((agree ⟨u,hu⟩).trans (eq.trans (agree ⟨v,hv⟩).symm))
    exact congrArg Subtype.val (j.injective e)
  have squareF(z:ℂ)(hz:z∈complexUnitDisk):F (F z)=z:=
    wi (fm (fm hz)) hz (by rw [pos _ (fm hz),pos _ hz,square])
  have smooth(z:ℂ)(hz:z∈complexUnitDisk):ContDiffAt ℝ ∞ W z:=by
    have ct:ContDiffAt ℝ ∞ (surfaceCartesianEquiv ∘ W) z:=contDiffAt_pi.mpr fun i=>
      (_root_.HarmonicAt.analyticAt (((geo _ hz).1.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM (ContinuousLinearMap.proj i))).contDiffAt
    have eq:coordinateToEuclidean ∘ (surfaceCartesianEquiv ∘ W)=W:=funext fun _=>surfaceEuclidean_toCartesian _
    exact eq ▸ (coordinateToEuclidean.contDiff.contDiffAt.comp z ct)
  have ch:ContDiffOn ℝ ∞ (H ∘ W) complexUnitDisk:=fun z hz=>
    (H.toContinuousLinearEquiv.contDiff.contDiffAt.comp z (smooth z hz)).contDiffWithinAt
  have DH(z:ℂ)(hz:z∈complexUnitDisk):fderiv ℝ (H ∘ W) z=
      H.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ W z):=
    (H.toContinuousLinearEquiv.hasFDerivAt.comp z ((smooth z hz).differentiableAt (by simp)).hasFDerivAt).fderiv
  have ct:ContinuousOn F complexUnitDisk:=continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp k.continuous).congr fun z=>(fv z).symm)
  obtain ⟨sf,conf⟩:=physical_isothermal_transition_geometry isOpen_ball isOpen_ball ch
    (fun z hz=>(smooth z hz).contDiffWithinAt)
    (fun z hz=>by rw [DH z hz];simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,H.inner_map_map,H.norm_map] using (geo z hz).2.1)
    (fun z hz=>(geo z hz).2.1)
    (fun z hz=>by rw [DH z hz];exact H.injective.comp (geo z hz).2.2)
    (fun z hz=>(geo z hz).2.2) ct fm pos
  let U:=j.symm ⟨p,pd⟩
  let V:=j.symm ⟨q,qd⟩
  have up:W (U:ℂ)=p:=(agree U).symm.trans (congrArg Subtype.val (j.apply_symm_apply _))
  have vq:W (V:ℂ)=q:=(agree V).symm.trans (congrArg Subtype.val (j.apply_symm_apply _))
  have uv:(U:ℂ)≠(V:ℂ):=fun e=>pq (up.symm.trans ((congrArg W e).trans vq))
  have fu:F (U:ℂ)=(U:ℂ):=wi (fm U.property) U.property (by rw [pos _ U.property,up,pf])
  have fV:F (V:ℂ)=(V:ℂ):=wi (fm V.property) V.property (by rw [pos _ V.property,vq,qf])
  refine ⟨F,fm,squareF,?_,pos,U,U.property,V,V.property,uv,up,vq,fu,fV⟩
  rcases conformal_disk_change_is_holomorphic_up_to_reflection (by norm_num) sf (fun z hz=>(conf z hz).1) with hol|anti
  · have zo:(0:ℂ)∈complexUnitDisk:=by simp
    obtain ⟨z,hz,move⟩:=true_axial_rotation_moves_a_regular_conformal_disk_point axis W
      ((smooth 0 zo).differentiableAt (by simp)) (geo 0 zo).2.2 (geo 0 zo).2.1.1
    obtain ⟨b,_,uniq⟩:=third_axis_disk_unique_fixed_point F fm squareF hol
      ⟨z,hz,fun e=>move ((pos z hz).symm.trans (congrArg W e))⟩
    exact (uv ((uniq U ⟨U.property,fu⟩).trans (uniq V ⟨V.property,fV⟩).symm)).elim
  · exact anti
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.equivariant_disk_parameter_for_actual_true_axial_rotation
