import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- Along a compact real analytic arc with a nonzero endpoint observable, only finitely
many exact heights between its endpoint heights can have vanishing observable at every
realization on the arc. The height function need only be continuous. -/
theorem a_nonzero_real_analytic_observable_on_a_compact_arc_can_miss_only_finitely_many_exact_height_levels_between_the_endpoint_heights
    (h g:ℝ→ℝ)(hc:ContinuousOn h (Icc 0 1))(ag:AnalyticOnNhd ℝ g (Icc 0 1))(nonzero:g 1≠0):
    {t:ℝ | t∈Icc (h 0) (h 1) ∧ ∀u∈Icc 0 1,h u=t → g u=0}.Finite:=by
  have notall:¬EqOn g 0 (Icc 0 1):=fun eq=>nonzero (eq (right_mem_Icc.mpr zero_le_one))
  have good:= (ag.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Icc).resolve_left notall
  have finite:((Icc (0:ℝ) 1) \ {u:ℝ|g u≠0}).Finite:=isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin good
  apply (finite.image h).subset
  rintro t ⟨ht,zero⟩
  obtain ⟨u,hu,eq⟩:=intermediate_value_Icc (zero_le_one:0≤(1:ℝ)) hc ht
  exact ⟨u,⟨hu,fun ne=>ne (zero u hu eq)⟩,eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonzero_real_analytic_observable_on_a_compact_arc_can_miss_only_finitely_many_exact_height_levels_between_the_endpoint_heights
