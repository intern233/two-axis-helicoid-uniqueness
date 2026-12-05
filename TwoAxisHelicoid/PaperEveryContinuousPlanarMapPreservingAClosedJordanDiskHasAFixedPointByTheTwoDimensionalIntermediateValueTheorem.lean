import TwoAxisHelicoid.PaperAContinuousRectangleHeightWithOppositeRadialSideSignsHasAWholeLevelContinuumSpanningBothAngularEdges
import TwoAxisHelicoid.ProvedPlanarSchoenflies
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Metric Topology
open scoped Topology unitInterval

/-- Brouwer's disk fixed point conclusion, obtained by taking a connected zero set
of the first component and using the intermediate value theorem on the second. -/
theorem every_continuous_map_of_the_plane_preserving_the_closed_unit_disk_has_a_fixed_point_in_the_disk
    (f:ℂ→ℂ)(cf:Continuous f)(preserves:MapsTo f (closedBall 0 1) (closedBall 0 1)):
    ∃z∈closedBall (0:ℂ) 1,f z=z:=by
  let p:=fun z:ℂ=>(max 1 ‖z‖)⁻¹ • z
  have pos(z:ℂ):0<max 1 ‖z‖:=zero_lt_one.trans_le (le_max_left _ _)
  have cp:Continuous p:=(continuous_const.max continuous_norm).inv₀ (fun z=>(pos z).ne') |>.smul continuous_id
  have room(z:ℂ):‖p z‖≤1:=by
    rw [show p z=_ from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pos z).le),inv_mul_eq_div]
    exact (div_le_one (pos z)).mpr (le_max_right _ _)
  have fixed(z:ℂ)(hz:‖z‖≤1):p z=z:=by simp [p,max_eq_left hz]
  let v:=f ∘ p
  have cv:Continuous v:=cf.comp cp
  have bounded(z:ℂ):‖v z‖≤1:=mem_closedBall_zero_iff.mp (preserves (mem_closedBall_zero_iff.mpr (room z)))
  let Z:=fun q:unitInterval×unitInterval=>Complex.mk (2*(q.1:ℝ)-1) (2*(q.2:ℝ)-1)
  have cZ:Continuous Z:=by
    have c:Continuous (fun q:unitInterval×unitInterval=>(2*(q.1:ℝ)-1,2*(q.2:ℝ)-1)):=by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp c
  let h:=fun q:unitInterval×unitInterval=>(Z q).re-(v (Z q)).re
  let g:=fun q:unitInterval×unitInterval=>(Z q).im-(v (Z q)).im
  have ch:Continuous h:=(continuous_re.comp cZ).sub (continuous_re.comp (cv.comp cZ))
  have cg:Continuous g:=(continuous_im.comp cZ).sub (continuous_im.comp (cv.comp cZ))
  have left(y:unitInterval):h (0,y)≤0:=by
    have b:=abs_le.mp ((abs_re_le_norm _).trans (bounded (Z (0,y))))
    change 2*0-1-(v (Z (0,y))).re≤0
    linarith [b.1]
  have right(y:unitInterval):0≤h (1,y):=by
    have b:=abs_le.mp ((abs_re_le_norm _).trans (bounded (Z (1,y))))
    change 0≤2*1-1-(v (Z (1,y))).re
    linarith [b.2]
  obtain ⟨K,_,con,hzero,⟨y,yk,y0⟩,z,zk,z1⟩:=a_single_compact_connected_level_set_crosses_both_angular_edges_of_a_rectangle h ch left right
  have lo:g y≤0:=by
    have b:=abs_le.mp ((abs_im_le_norm _).trans (bounded (Z y)))
    change 2*(y.2:ℝ)-1-(v (Z y)).im≤0
    rw [y0];change 2*0-1-(v (Z y)).im≤0;linarith [b.1]
  have hi:0≤g z:=by
    have b:=abs_le.mp ((abs_im_le_norm _).trans (bounded (Z z)))
    change 0≤2*(z.2:ℝ)-1-(v (Z z)).im
    rw [z1];change 0≤2*1-1-(v (Z z)).im;linarith [b.2]
  obtain ⟨q,qk,zero⟩:=con.isPreconnected.intermediate_value yk zk cg.continuousOn (show (0:ℝ)∈Icc (g y) (g z) from ⟨lo,hi⟩)
  have eq:Z q=v (Z q):=Complex.ext (sub_eq_zero.mp (hzero q qk)) (sub_eq_zero.mp zero)
  have inDisk:‖Z q‖≤1:=(congrArg norm eq).trans_le (bounded _)
  refine ⟨Z q,mem_closedBall_zero_iff.mpr inDisk,?_⟩
  simpa only [v,comp_apply,fixed _ inDisk] using eq.symm

theorem every_continuous_map_preserving_a_closed_schoenflies_disk_has_a_fixed_point
    (F:ℂ≃ₜℂ)(g:ℂ→ℂ)(cg:Continuous g)(stable:MapsTo g (F '' closedBall (0:ℂ) 1) (F '' closedBall (0:ℂ) 1)):
    ∃z∈F '' closedBall (0:ℂ) 1,g z=z:=by
  let f:=F.symm ∘ g ∘ F
  have cf:Continuous f:=F.symm.continuous.comp (cg.comp F.continuous)
  have maps:MapsTo f (closedBall 0 1) (closedBall 0 1):=by
    intro z hz;obtain ⟨w,hw,eq⟩:=stable ⟨z,hz,rfl⟩
    change F.symm (g (F z))∈_
    rwa [←eq,F.symm_apply_apply]
  obtain ⟨z,hz,fix⟩:=every_continuous_map_of_the_plane_preserving_the_closed_unit_disk_has_a_fixed_point_in_the_disk f cf maps
  refine ⟨F z,⟨z,hz,rfl⟩,?_⟩
  exact (F.apply_symm_apply _).symm.trans (congrArg F fix)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_continuous_map_of_the_plane_preserving_the_closed_unit_disk_has_a_fixed_point_in_the_disk
#print axioms TwoAxisHelicoid.Paper.every_continuous_map_preserving_a_closed_schoenflies_disk_has_a_fixed_point
