import TwoAxisHelicoid.PaperTheProjectedSemicircleControlsHeightErrorsAtBothEdges
import Mathlib.Topology.Connected.LocallyConnected
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology unitInterval

theorem a_positive_point_in_the_closure_of_a_material_nodal_component_belongs_to_it
    {M:Type*}[TopologicalSpace M](h:M→ℝ){p q:M}(hp:0<h p)
    (cq:q∈closure (connectedComponentIn {w:M|0<h w} p))(hq:0<h q):
    q∈connectedComponentIn {w:M|0<h w} p:=by
  let U:Set M:={w|0<h w}
  let C:=connectedComponentIn U p
  have pre:IsPreconnected (insert q C):=(isPreconnected_connectedComponentIn).subset_closure
    (subset_insert q C) (insert_subset cq subset_closure)
  exact (pre.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hp))
    (insert_subset hq (connectedComponentIn_subset U p))) (mem_insert q C)

/-- The entire segment between an interior material point and a point of
another domain must encounter the nonpositive set. -/
theorem an_angular_path_from_a_positive_material_component_to_its_outside_crosses_nonpositive_height
    {M:Type*}[TopologicalSpace M](h:M→ℝ)(G:unitInterval→M)(cont:Continuous G){p:M}
    {a b:unitInterval}(ha:G a∈connectedComponentIn {q:M|0<h q} p)(hb:G b∉connectedComponentIn {q:M|0<h q} p):
    ∃t∈uIcc a b,h (G t)≤0:=by
  by_contra! positive
  have path:IsPreconnected (G '' uIcc a b):=(isPreconnected_uIcc).image _ cont.continuousOn
  have nearby:=path.subset_connectedComponentIn (mem_image_of_mem G left_mem_uIcc)
    (show G '' uIcc a b⊆{q|0<h q} from fun q hq=>by rcases hq with ⟨v,hv,rfl⟩;exact positive v hv)
  exact hb (connectedComponentIn_eq ha ▸ nearby (mem_image_of_mem G right_mem_uIcc))

/-- Clipping a positive material component to zero on its complement never
increases the Lipschitz constant of the physical height on a true arc. -/
theorem a_clipped_positive_material_component_has_the_same_angular_height_speed
    {M:Type*}[TopologicalSpace M](h:M→ℝ)(G:unitInterval→M)(cont:Continuous G)(p:M){K:ℝ}(nonneg:0≤K)
    (speed:∀a b:unitInterval,|h (G a)-h (G b)|≤K*dist a b):
    let C:=connectedComponentIn {q:M|0<h q} p
    let v:=fun a:unitInterval=>Set.indicator C h (G a)
    ∀a b:unitInterval,|v a-v b|≤K*dist a b:=by
  classical
  intro C v
  have across(a b:unitInterval)(ha:G a∈C)(hb:G b∉C):h (G a)≤K*dist a b:=by
    obtain ⟨t,ht,low⟩:=an_angular_path_from_a_positive_material_component_to_its_outside_crosses_nonpositive_height h G cont ha hb
    have dd:dist a t≤dist a b:=by
      change |(a:ℝ)-(t:ℝ)|≤|(a:ℝ)-(b:ℝ)|
      rcases le_total a b with le|ge
      · rw [uIcc_of_le le] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr (show (a:ℝ)≤t from ht.1)),abs_of_nonpos (sub_nonpos.mpr (show (a:ℝ)≤b from le))]
        linarith only [show (t:ℝ)≤b from ht.2]
      · rw [uIcc_of_ge ge] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr (show (t:ℝ)≤a from ht.2)),abs_of_nonneg (sub_nonneg.mpr (show (b:ℝ)≤a from ge))]
        linarith only [show (b:ℝ)≤t from ht.1]
    have bound: h (G a)-h (G t)≤K*dist a t:=(le_abs_self _).trans (speed a t)
    linarith only [low,bound,mul_le_mul_of_nonneg_left dd nonneg]
  intro a b
  by_cases ha:G a∈C <;> by_cases hb:G b∈C
  · simpa only [v,indicator_of_mem ha,indicator_of_mem hb] using speed a b
  · have ar:0<h (G a):=connectedComponentIn_subset {q:M|0<h q} p ha
    rw [show v a=h (G a) from indicator_of_mem ha _,show v b=0 from indicator_of_notMem hb _,sub_zero,abs_of_pos ar]
    exact across a b ha hb
  · have br:0<h (G b):=connectedComponentIn_subset {q:M|0<h q} p hb
    rw [show v a=0 from indicator_of_notMem ha _,show v b=h (G b) from indicator_of_mem hb _,zero_sub,abs_neg,abs_of_pos br,dist_comm a b]
    exact across b a hb ha
  · simp only [v,indicator_of_notMem ha,indicator_of_notMem hb,sub_self,abs_zero]
    exact mul_nonneg nonneg dist_nonneg
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_positive_point_in_the_closure_of_a_material_nodal_component_belongs_to_it
#print axioms TwoAxisHelicoid.Paper.an_angular_path_from_a_positive_material_component_to_its_outside_crosses_nonpositive_height
#print axioms TwoAxisHelicoid.Paper.a_clipped_positive_material_component_has_the_same_angular_height_speed
