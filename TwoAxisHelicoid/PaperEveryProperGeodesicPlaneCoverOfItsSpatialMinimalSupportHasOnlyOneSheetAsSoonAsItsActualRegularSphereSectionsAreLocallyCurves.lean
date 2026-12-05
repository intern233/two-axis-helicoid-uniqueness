import TwoAxisHelicoid.PaperAPlaneCoverWithAProperInvariantExhaustionByRegularLevelCurvesHasExactlyOneSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology
open scoped Topology

/-- The proper limiting physical plane is a closed embedding whenever the actual
range projection is a covering and arbitrarily large squared radial levels have true
one-dimensional charts. No orientation of the target surface is needed. -/
theorem a_proper_parameter_plane_covering_its_spatial_support_is_a_closed_embedding_from_cofinal_actual_regular_radial_sections
    {E3:Type*}[NormedAddCommGroup E3][ProperSpace E3](F:ℂ→E3)(pr:IsProperMap F)(cover:IsCoveringMap (rangeFactorization F))
    (regular:∀B:ℝ,∃R>B,∀q:{z:ℂ|‖F z‖^2=R},∃e:OpenPartialHomeomorph {z:ℂ|‖F z‖^2=R} ℝ,q∈e.source):
    Topology.IsClosedEmbedding F:=by
  let h:=fun z:ℂ=>‖F z‖^2
  have ch:Continuous h:=pr.continuous.norm.pow 2
  have compact(R:ℝ):IsCompact {z:ℂ|h z≤R}:=by
    apply (pr.isCompact_preimage (isCompact_closedBall (0:E3) (R+1))).of_isClosed_subset (isClosed_le ch continuous_const)
    intro z hz
    apply mem_closedBall_zero_iff.mpr
    change ‖F z‖^2≤R at hz
    nlinarith [sq_nonneg (‖F z‖-1),sq_nonneg ‖F z‖]
  have inj:=a_cover_from_the_plane_with_a_proper_fiber_invariant_exhaustion_and_cofinal_regular_levels_is_injective cover h ch compact
    (fun x y eq=>congrArg (fun v:E3=>‖v‖^2) (congrArg Subtype.val eq)) regular
  exact Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨pr.continuous,fun _ _ eq=>inj (Subtype.ext eq),pr.isClosedMap⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_proper_parameter_plane_covering_its_spatial_support_is_a_closed_embedding_from_cofinal_actual_regular_radial_sections
