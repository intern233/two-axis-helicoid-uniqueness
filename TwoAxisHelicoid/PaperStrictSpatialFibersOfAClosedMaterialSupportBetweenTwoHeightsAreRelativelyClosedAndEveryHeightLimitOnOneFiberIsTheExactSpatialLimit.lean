import TwoAxisHelicoid.PaperEveryStrictInteriorSeedOfASecondarySlabExtendsOnTheSameOriginalMaterialThroughAUniformProjectionDiskThroughoutTheExteriorBeyondAUniversalMultipleOfItsFullThickness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology
theorem a_strict_spatial_fiber_of_a_closed_material_trace_is_sequentially_closed_at_every_interior_height_and_scalar_convergence_recovers_the_actual_spatial_limit
    {L:Set E3}(cl:IsClosed L){n:E3}(un:‖n‖=1)(v:E3)(lo hi:ℝ):
    let P:=concentrationPlaneProjection un
    let H:=fun x:E3=>inner ℝ n x
    let K:={x:E3|x∈L ∧ P x=P v ∧ H x∈Ioo lo hi}
    let lift:=fun t:ℝ=>v+(t-H v) • n
    Injective (fun x:K=>H x.val) ∧ (∀t:ℝ,P (lift t)=P v ∧ H (lift t)=t) ∧
    (∀f:ℕ→K,∀t:ℝ,Tendsto (fun j=>H (f j).val) atTop (𝓝 t) → Tendsto (fun j=>(f j).val) atTop (𝓝 (lift t))) ∧
    (∀f:ℕ→K,∀t∈Ioo lo hi,Tendsto (fun j=>H (f j).val) atTop (𝓝 t) → ∃z:K,H z.val=t):=by
  intro P H K lift
  have id(t:ℝ):P (lift t)=P v ∧ H (lift t)=t:=by
    refine ⟨?_,?_⟩
    · change P (v+(t-H v) • n)=P v
      rw [P.map_add,P.map_smul,(concentrationPlaneProjection_properties un).2.1,smul_zero,add_zero]
    · change inner ℝ n (v+(t-H v) • n)=t
      rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,un,one_pow,mul_one]
      change H v+(t-H v)=t
      ring
  have rep(x:K):x.val=lift (H x.val):=a_spatial_point_with_prescribed_projection_is_the_exact_normal_displacement_from_its_planar_foot un x.val v x.property.2.1
  have ct:Continuous lift:=continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have cv(f:ℕ→K)(t:ℝ)(ht:Tendsto (fun j=>H (f j).val) atTop (𝓝 t)):Tendsto (fun j=>(f j).val) atTop (𝓝 (lift t)):=
    (ct.continuousAt.tendsto.comp ht).congr (fun j=>(rep _).symm)
  refine ⟨fun x y h=>Subtype.ext ((rep x).trans ((congrArg lift h).trans (rep y).symm)),id,cv,?_⟩
  intro f t bound ht
  have mem:lift t∈L:=cl.mem_of_tendsto (cv f t ht) (.of_forall fun j=>(f j).property.1)
  exact ⟨⟨lift t,mem,(id t).1,(id t).2.symm ▸ bound⟩,(id t).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_strict_spatial_fiber_of_a_closed_material_trace_is_sequentially_closed_at_every_interior_height_and_scalar_convergence_recovers_the_actual_spatial_limit
