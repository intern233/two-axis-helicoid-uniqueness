import TwoAxisHelicoid.Vendor.Plateau.Topology.FirstExit
import TwoAxisHelicoid.PaperEveryPrimaryLeafAtANonflatRegularHeightOfAFirstMergerMeetsEveryLargerSphereAtItsOwnExactHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem any_path_from_inside_a_projected_cylinder_to_its_exterior_has_a_first_boundary_point_in_the_closure_of_a_connected_strictly_interior_set_containing_its_start
    {M:Type*}[TopologicalSpace M](P:M→ℂ)(pc:Continuous P){x z:M}(g:Path x z){R:ℝ}
    (start:‖P x‖<R)(finish:R≤‖P z‖):
    ∃y:M,‖P y‖=R ∧ ∃T:Set M,IsConnected T ∧ x∈T ∧ y∈closure T ∧ ∀v∈T,‖P v‖<R := by
  let f:=fun t:ℝ=>‖P (g.extend t)‖
  have fc:Continuous f:=(pc.comp g.continuous_extend).norm
  obtain ⟨t,ht,prior,edge⟩:=DifferentialGeometry.exists_first_exit_frontier_of_not_mem_interior (K:=Iio R) zero_lt_one fc.continuousOn (by simpa only [interior_Iio,mem_Iio,f,g.extend_zero] using start) (by simpa only [interior_Iio,mem_Iio,f,g.extend_one,not_lt] using finish)
  have val:f t=R:=by simpa only [frontier_Iio,mem_singleton_iff] using edge
  let T:=g.extend '' Ico 0 t
  have h0:(0:ℝ)∈Ico 0 t:=⟨le_rfl,ht.1⟩
  have tc:t∈closure (Ico 0 t):=by rw [closure_Ico ht.1.ne];exact ⟨ht.1.le,le_rfl⟩
  refine ⟨g.extend t,val,T,?_,?_,?_,?_⟩
  · exact (isConnected_Ico ht.1).image g.extend g.continuous_extend.continuousOn
  · exact ⟨0,h0,g.extend_zero⟩
  · exact image_closure_subset_closure_image g.continuous_extend ⟨t,tc,rfl⟩
  · rintro _ ⟨s,hs,rfl⟩
    simpa only [interior_Iio,mem_Iio] using prior s hs
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_path_from_inside_a_projected_cylinder_to_its_exterior_has_a_first_boundary_point_in_the_closure_of_a_connected_strictly_interior_set_containing_its_start
