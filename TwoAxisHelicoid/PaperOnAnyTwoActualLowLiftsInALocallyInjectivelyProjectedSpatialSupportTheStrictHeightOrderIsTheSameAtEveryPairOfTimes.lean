import TwoAxisHelicoid.PaperBidirectionalLowLoopLiftsWithStrictOrderAndFinitePositiveFiberBandsHaveOneConsistentOrientationOfInfinitelyManyWholeStrictlyDescendingTurnsConvergingToZero
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
/-- The ambient support may have empty interior. At a contact only relative neighborhood injectivity on this support is needed to transport strict vertical order between arbitrary times. -/
theorem on_any_two_lifts_in_a_spatial_support_with_locally_injective_projection_the_strict_height_order_at_one_time_is_equivalent_to_the_same_order_at_any_other_time
    {M B:Type*}[TopologicalSpace M][T2Space M](P:M→B)(h:M→ℝ)(hc:Continuous h)(S:Set M)
    (f g:C(unitInterval,M))(lands:∀t,f t∈S ∧ g t∈S)(projected:∀t,P (f t)=P (g t))
    (localInj:∀t,∃U∈𝓝 (g t),InjOn P (U∩S))
    (separate:∀x∈S,∀y∈S,P x=P y→h x=h y→x=y):
    ∀s t:unitInterval,h (f s)<h (g s) ↔ h (f t)<h (g t):=by
  let E:={t:unitInterval|f t=g t}
  have cl:IsClosed E:=isClosed_eq f.continuous g.continuous
  have op:IsOpen E:=by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨U,un,one⟩:=localInj t
    have fn:U∈𝓝 (f t):=(show f t=g t from ht) ▸ un
    filter_upwards [f.continuous.continuousAt.preimage_mem_nhds fn,g.continuous.continuousAt.preimage_mem_nhds un] with j fj gj
    exact one ⟨fj,(lands j).1⟩ ⟨gj,(lands j).2⟩ (projected j)
  have one(s t:unitInterval)(prior:h (f s)<h (g s)):h (f t)<h (g t):=by
    by_contra! crossed
    let d:=fun u:unitInterval=>h (g u)-h (f u)
    have dc:Continuous d:=(hc.comp g.continuous).sub (hc.comp f.continuous)
    obtain ⟨u,eq⟩:=intermediate_value_univ (f:=d) t s dc (show (0:ℝ)∈Icc (d t) (d s) from ⟨sub_nonpos.mpr crossed,sub_nonneg.mpr prior.le⟩)
    have meet:f u=g u:=separate _ (lands u).1 _ (lands u).2 (projected u) (sub_eq_zero.mp eq).symm
    have all:E=univ:=IsClopen.eq_univ ⟨cl,op⟩ ⟨u,meet⟩
    exact prior.ne (congrArg h (show f s=g s from (show s∈E from all ▸ mem_univ _)))
  exact fun s t=>⟨one s t,one t s⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_any_two_lifts_in_a_spatial_support_with_locally_injective_projection_the_strict_height_order_at_one_time_is_equivalent_to_the_same_order_at_any_other_time

