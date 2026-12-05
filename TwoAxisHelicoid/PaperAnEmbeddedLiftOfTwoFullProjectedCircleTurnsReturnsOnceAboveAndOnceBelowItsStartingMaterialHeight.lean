import TwoAxisHelicoid.PaperEveryLowComponentWithTwoOppositeHeightReturnsOverAFinitePhysicalFiberMeetsTheZeroLevel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology
/-- On an embedded lift over two full turns, the difference of heights
over the same projected angle never vanishes. The two end points therefore
lie strictly on opposite sides of the height of its midpoint. -/
theorem two_turns_of_an_embedded_material_lift_return_to_opposite_sides_of_the_initial_height
    {X Y:Type*}[TopologicalSpace X](P:X→Y)(h:X→ℝ)(ch:Continuous h)
    (C:Set X)(emb:InjOn (fun p:X=>(P p,h p)) C){T:ℝ}(tp:0<T)
    (f:ℝ→X)(cf:ContinuousOn f (Icc (-T) T))(inj:InjOn f (Icc (-T) T))
    (inside:MapsTo f (Icc (-T) T) C)
    (same:∀t∈Icc (-T) 0,P (f (t+T))=P (f t)):
    ∃u v:X,u∈connectedComponentIn C (f 0) ∧ v∈connectedComponentIn C (f 0) ∧
      P u=P (f 0) ∧ P v=P (f 0) ∧ h u<h (f 0) ∧ h (f 0)<h v:=by
  let I:=Icc (-T) (0:ℝ)
  let J:=Icc (-T) T
  have incl:I⊆J:=Icc_subset_Icc_right tp.le
  have shift:MapsTo (fun t=>t+T) I J:=by intro t ht;exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let d:=fun t:ℝ=>h (f (t+T))-h (f t)
  have dc:ContinuousOn d I:=((ch.continuousOn.comp cf (mapsTo_univ _ _)).comp (continuous_id.add continuous_const).continuousOn shift).sub
    ((ch.continuousOn.comp cf (mapsTo_univ _ _)).mono incl)
  have dn(t:ℝ)(ht:t∈I):d t≠0:=by
    intro e
    have hEq:h (f (t+T))=h (f t):=sub_eq_zero.mp e
    have eq:=emb (inside (shift ht)) (inside (incl ht)) (Prod.ext (same t ht) hEq)
    have eq':t+T=t:=inj (shift ht) (incl ht) eq
    linarith
  have before:-T∈I:=⟨le_rfl,by linarith⟩
  have mid:(0:ℝ)∈I:=⟨by linarith,le_rfl⟩
  have p0:(0:ℝ)∈J:=incl mid
  have p1:T∈J:=⟨by linarith,le_rfl⟩
  have isub:f '' J ⊆ connectedComponentIn C (f 0):=
    (isPreconnected_Icc.image f cf).subset_connectedComponentIn (mem_image_of_mem f p0) (image_subset_iff.mpr inside)
  have left:P (f (-T))=P (f 0):=by simpa only [neg_add_cancel] using (same (-T) before).symm
  have right:P (f T)=P (f 0):=by simpa only [zero_add] using same 0 mid
  have atL:d (-T)=h (f 0)-h (f (-T)):=by simp [d]
  have atR:d 0=h (f T)-h (f 0):=by simp [d]
  have Lc:=isub (mem_image_of_mem f (incl before))
  have Rc:=isub (mem_image_of_mem f p1)
  rcases lt_or_gt_of_ne (dn (-T) before) with dnL|dpL
  · have dnR:d 0<0:=by
      by_contra! np
      obtain ⟨t,ht,hz⟩:=isPreconnected_Icc.intermediate_value before mid dc ⟨dnL.le,np⟩
      exact dn t ht hz
    exact ⟨f T,f (-T),Rc,Lc,right,left,sub_neg.mp (atR ▸ dnR),sub_neg.mp (atL ▸ dnL)⟩
  · have dpR:0<d 0:=by
      by_contra! nn
      obtain ⟨t,ht,hz⟩:=isPreconnected_Icc.intermediate_value mid before dc ⟨nn,dpL.le⟩
      exact dn t ht hz
    exact ⟨f (-T),f T,Lc,Rc,left,right,sub_pos.mp (atL ▸ dpL),sub_pos.mp (atR ▸ dpR)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_turns_of_an_embedded_material_lift_return_to_opposite_sides_of_the_initial_height
