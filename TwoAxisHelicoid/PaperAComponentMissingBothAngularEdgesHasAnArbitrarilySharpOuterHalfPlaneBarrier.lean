import TwoAxisHelicoid.PaperARealMaterialNodalComponentRetainsTheFullAngularLipschitzEstimateWhenClippedToZero
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology unitInterval

theorem an_actual_positive_nodal_component_missing_both_material_edges_has_the_semicircular_linear_barrier
    {M:Type*}[TopologicalSpace M](h:M→ℝ)(G:unitInterval→M)(cont:Continuous G)(p:M)
    {r k:ℝ}(rp:0≤r)(kp:0≤k)
    (speed:∀a b:unitInterval,|h (G a)-h (G b)|≤(k*r)*dist a b)
    (left:G 0∉connectedComponentIn {q:M|0<h q} p)(right:G 1∉connectedComponentIn {q:M|0<h q} p):
    ∀t:unitInterval,G t∈connectedComponentIn {q:M|0<h q} p →
      h (G t)≤k*(r*Real.sin (Real.pi*(t:ℝ))):=by
  classical
  let C:=connectedComponentIn {q:M|0<h q} p
  let v:=fun a:unitInterval=>Set.indicator C h (G a)
  have all:=a_clipped_positive_material_component_has_the_same_angular_height_speed h G cont p (mul_nonneg kp rp) speed
  have lo:v 0=0:=indicator_of_notMem left _
  have hi:v 1=0:=indicator_of_notMem right _
  have ds(a b:unitInterval):|-v a- -v b|≤(k*r)*dist a b:=by
    rw [neg_sub_neg,abs_sub_comm];exact all a b
  have result:=semicircle_edge_sign_and_angular_speed_give_a_linear_height_barrier (fun t=> -v t) rp kp (by simp [lo]) (by simp [hi]) ds
  intro t ct
  have low:=result t
  change 0≤ -v t+k*(r*Real.sin (Real.pi*(t:ℝ))) at low
  rw [show v t=h (G t) from indicator_of_mem ct _] at low
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_positive_nodal_component_missing_both_material_edges_has_the_semicircular_linear_barrier
