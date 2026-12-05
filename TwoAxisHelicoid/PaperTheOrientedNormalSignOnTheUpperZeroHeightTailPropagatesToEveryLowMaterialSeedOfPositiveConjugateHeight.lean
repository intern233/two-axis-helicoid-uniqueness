import TwoAxisHelicoid.PaperEveryDistantLowPhysicalMaterialPointConnectsWithinItsOwnTransverseCylinderToAnActualZeroOfAxialHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex
/-- Along a connected material window, a continuous real measurement with
no zeros has the same strict sign as its value at any fixed point. -/
theorem every_nonzero_continuous_material_test_on_a_connected_window_preserves_positivity
    {X:Type*}[TopologicalSpace X]{C:Set X}(pc:IsPreconnected C){f:X→ℝ}(fc:ContinuousOn f C)
    (nz:∀q∈C,f q≠0){p q:X}(pm:p∈C)(qm:q∈C):0<f p ↔ 0<f q:=by
  constructor
  · intro pp
    by_contra! nn
    obtain ⟨v,hv,eq⟩:=pc.intermediate_value qm pm fc ⟨nn,pp.le⟩
    exact nz v hv eq
  · intro pp
    by_contra! nn
    obtain ⟨v,hv,eq⟩:=pc.intermediate_value pm qm fc ⟨nn,pp.le⟩
    exact nz v hv eq

/-- The sign determined at far zero-height points on the positive conjugate
side of a genuine end is inherited by all sufficiently low original points
on that same side. -/
theorem the_oriented_normal_sign_on_the_positive_pure_imaginary_height_ray_controls_every_low_original_material_sample
    {X:Type*}[TopologicalSpace X](P:X→ℂ)(h n t:X→ℝ)(nc:Continuous n)
    {B η A D:ℝ}(connected:∀p:X,B≤‖P p‖→|h p|≤η*‖P p‖→
      let C:={q:X|‖P q‖=‖P p‖ ∧ |h q|≤‖P p‖}
      p∈C ∧ (∀q∈C,n q≠0) ∧ ∃q∈connectedComponentIn C p,h q=0)
    (regular:∀q:X,A≤‖P q‖ → ContinuousAt t q ∧ t q≠0)
    (direct:Bool)(pure:∀q:X,D≤‖P q‖→h q=0→0<t q→if direct then n q<0 else 0<n q):
    ∀p:X,max B (max A D)≤‖P p‖→|h p|≤η*‖P p‖→0<t p→if direct then n p<0 else 0<n p:=by
  intro p large low side
  have bp: B≤‖P p‖:=(le_max_left _ _).trans large
  have adp:= (le_max_right B (max A D)).trans large
  let C:={q:X|‖P q‖=‖P p‖ ∧ |h q|≤‖P p‖}
  let V:=connectedComponentIn C p
  obtain ⟨pm,reg,q,qm,zero⟩:=connected p bp low
  have inc:V⊆C:=connectedComponentIn_subset _ _
  have largeA(v:X)(hv:v∈V):A≤‖P v‖:=by rw [(inc hv).1];exact (le_max_left _ _).trans adp
  have pset:p∈V:=mem_connectedComponentIn pm
  have conn:IsPreconnected V:=isPreconnected_connectedComponentIn
  have sideQ:0<t q:=(every_nonzero_continuous_material_test_on_a_connected_window_preserves_positivity conn
    (fun v hv=>(regular v (largeA v hv)).1.continuousWithinAt) (fun v hv=>(regular v (largeA v hv)).2) pset qm).mp side
  have pureQ:=pure q (by rw [(inc qm).1];exact (le_max_right _ _).trans adp) zero sideQ
  cases direct
  · exact (every_nonzero_continuous_material_test_on_a_connected_window_preserves_positivity conn nc.continuousOn (fun v hv=>reg v (inc hv)) qm pset).mp pureQ
  · have neg:=every_nonzero_continuous_material_test_on_a_connected_window_preserves_positivity (f:=fun v=>-n v) conn nc.neg.continuousOn
      (fun v hv=>neg_ne_zero.mpr (reg v (inc hv))) qm pset
    exact neg_pos.mp (neg.mp (neg_pos.mpr pureQ))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_oriented_normal_sign_on_the_positive_pure_imaginary_height_ray_controls_every_low_original_material_sample
