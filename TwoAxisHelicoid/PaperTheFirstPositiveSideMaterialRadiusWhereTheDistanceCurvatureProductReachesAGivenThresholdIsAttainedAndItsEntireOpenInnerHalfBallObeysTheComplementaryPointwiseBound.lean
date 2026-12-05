import TwoAxisHelicoid.PaperAllOriginalSamplesNearNonzeroSingularitiesHaveIntrinsicControlledBlowupPairs
import Mathlib.Topology.Order.Compact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The first positive-side bad radius is attained on a compact material
sublevel. If the contact has strictly positive height and its curvature
product exceeds the threshold, the physical radius has a genuine local
minimum there. -/
theorem the_first_positive_halfspace_radius_where_the_true_distance_times_curvature_reaches_a_threshold_is_attained_and_bounds_every_inner_original_material_point {M:Type*}[TopologicalSpace M](X:M→E3)(proper:IsProperMap X)
    (κ:M→ℝ)(continuousκ:Continuous κ)(p q:M)(n:E3){H:ℝ}(hp:0<H):
    let d:=fun x:M=>dist (X x) (X p)
    let h:=fun x:M=>inner ℝ (X x-X p) n
    0≤h q→H≤d q*κ q→∃z:M,0<d z ∧ d z≤d q ∧ 0≤h z ∧ H≤d z*κ z ∧
      (∀x:M,0≤h x→d x<d z→d x*κ x<H) ∧ (0<h z→H=d z*κ z ∨ IsLocalMin d z) := by
  intro d h side high
  have dc:Continuous d:=proper.continuous.dist continuous_const
  have hc:Continuous h:=(proper.continuous.sub continuous_const).inner continuous_const
  have pc:Continuous (fun x=>d x*κ x):=dc.mul continuousκ
  let V:=X ⁻¹' closedBall (X p) (d q) ∩ ({x:M|0≤h x} ∩ {x:M|H≤d x*κ x})
  have co:IsCompact V:=(proper.isCompact_preimage (isCompact_closedBall _ _)).inter_right ((isClosed_le continuous_const hc).inter (isClosed_le continuous_const pc))
  have inq:q∈V:=⟨mem_closedBall.mpr le_rfl,side,high⟩
  obtain ⟨z,inz,best⟩:=co.exists_isMinOn ⟨q,inq⟩ dc.continuousOn
  have zp:0<d z:=by
    apply lt_of_le_of_ne dist_nonneg
    intro eq
    have ge:=inz.2.2
    change H≤d z*κ z at ge
    change 0=d z at eq
    rw [←eq,zero_mul] at ge
    exact hp.not_ge ge
  have innerBound(x:M)(sx:0≤h x)(lt:d x<d z):d x*κ x<H:=by
    apply lt_of_not_ge
    intro cross
    have ix:x∈V:=⟨mem_closedBall.mpr (lt.le.trans (best inq)),sx,cross⟩
    exact lt.not_ge (best ix)
  refine ⟨z,zp,best inq,inz.2.1,inz.2.2,innerBound,?_⟩
  intro strict
  rcases (show H≤d z*κ z from inz.2.2).eq_or_lt with eq|strong
  · exact Or.inl eq
  · right
    filter_upwards [hc.continuousAt.eventually_const_lt strict,pc.continuousAt.eventually_const_lt strong] with x above beyond
    exact le_of_not_gt (fun lower=>(innerBound x above.le lower).not_gt beyond)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_first_positive_halfspace_radius_where_the_true_distance_times_curvature_reaches_a_threshold_is_attained_and_bounds_every_inner_original_material_point
