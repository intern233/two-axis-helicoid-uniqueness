import TwoAxisHelicoid.PaperAContinuousRectangleHeightWithOppositeRadialSideSignsHasAWholeLevelContinuumSpanningBothAngularEdges
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology unitInterval

theorem an_actual_continuous_complex_height_with_opposite_angular_real_signs_and_opposite_radial_norm_bounds_on_a_rectangle_attains_a_pure_imaginary_value_of_the_prescribed_norm
    (G:C(unitInterval × unitInterval,ℂ)){b:ℝ}
    (left:∀r,(G (0,r)).re≤0)(right:∀r,0≤(G (1,r)).re)
    (lower:∀t,‖G (t,0)‖≤b)(upper:∀t,b≤‖G (t,1)‖):
    ∃v:unitInterval × unitInterval,(G v).re=0 ∧ ‖G v‖=b:=by
  obtain ⟨K,_,conn,level,⟨p,pk,bot⟩,⟨q,qk,top⟩⟩:=a_single_compact_connected_level_set_crosses_both_angular_edges_of_a_rectangle
    (fun z=>(G z).re) (Complex.continuous_re.comp G.continuous) left right
  have low:‖G p‖≤b:=by obtain ⟨x,y⟩:=p;change y=0 at bot;subst y;exact lower x
  have high:b≤‖G q‖:=by obtain ⟨x,y⟩:=q;change y=1 at top;subst y;exact upper x
  obtain ⟨z,zk,eq⟩:=conn.isPreconnected.intermediate_value pk qk G.continuous.norm.continuousOn (show b∈Icc ‖G p‖ ‖G q‖ from ⟨low,high⟩)
  exact ⟨z,level z zk,eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_continuous_complex_height_with_opposite_angular_real_signs_and_opposite_radial_norm_bounds_on_a_rectangle_attains_a_pure_imaginary_value_of_the_prescribed_norm
