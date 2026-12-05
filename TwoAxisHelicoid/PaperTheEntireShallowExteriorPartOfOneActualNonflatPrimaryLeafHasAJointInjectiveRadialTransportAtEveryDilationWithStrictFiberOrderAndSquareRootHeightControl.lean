import TwoAxisHelicoid.PaperJointExteriorRadialTransportOnAnySinglePhysicalNonflatPrimaryLeafPreservesEveryEqualityAndEveryStrictHeightOrderOfItsOriginalFibersAtAllRadii
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem the_whole_shallow_exterior_domain_of_each_actual_nonflat_primary_leaf_has_one_continuous_radial_transport_injective_at_every_dilation_and_strictly_ordered_on_all_fibers
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃C:ℝ,0<C ∧ ∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      let S: Set E3:={p | p∈D.atlas.leaf x ∧ B<‖P p‖ ∧ h p∈Ioo (0:ℝ) (d*‖P p‖)}
      ∃F:C(Ici (0:ℝ)×S,E3),(∀p,F (⟨(0:ℝ),show (0:ℝ)≤0 from le_rfl⟩,p)=p.val) ∧
        (∀u p,F (u,p)∈D.atlas.leaf x ∧ P (F (u,p))=(Real.exp u.val:ℂ)*P p.val ∧
          h (F (u,p))∈Ioc (0:ℝ) (C*Real.exp (u.val/2)*h p.val)) ∧
        ∀u,Injective (fun p:S=>F (u,p)) ∧ ∀p q:S,P p.val=P q.val →
          (h (F (u,p))<h (F (u,q)) ↔ h p.val<h q.val) := by
  intro P h
  obtain ⟨C,cp,B,bp,d,dp,all⟩:=one_joint_outward_radial_transport_of_any_continuous_low_family_on_a_nonflat_primary_leaf_preserves_all_fiber_equalities_and_strict_vertical_orders_simultaneously_at_all_exterior_radii_uniformly_in_the_parameter_space D flat normal
  refine ⟨C,cp,B,bp,d,dp,?_⟩
  intro x xr nf S
  let p:C(S,E3):=⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨F,base,fields,order⟩:=all x xr nf p (fun q=>q.property)
  refine ⟨F,base,fields,?_⟩
  intro u
  refine ⟨?_,fun v w eq=>(order v w eq u).2⟩
  intro v w equal
  have same:P (p v)=P (p w):=by
    have pe:=congrArg P equal
    change P (F (u,v))=P (F (u,w)) at pe
    rw [(fields u v).2.1,(fields u w).2.1] at pe
    exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos u.val).ne') pe
  exact Subtype.ext ((order v w same u).1.mp equal)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_whole_shallow_exterior_domain_of_each_actual_nonflat_primary_leaf_has_one_continuous_radial_transport_injective_at_every_dilation_and_strictly_ordered_on_all_fibers
