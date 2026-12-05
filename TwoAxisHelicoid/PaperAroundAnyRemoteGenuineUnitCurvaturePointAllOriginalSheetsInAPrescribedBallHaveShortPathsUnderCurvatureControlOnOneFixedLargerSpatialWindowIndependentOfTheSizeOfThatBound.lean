import TwoAxisHelicoid.PaperSpatialCurvatureControlInOneFixedWindowOnAnActualSphereCutDiskBoundsTheTruePathCostOfEveryPointInItsSmallerConnectedComponent
import TwoAxisHelicoid.PaperEveryMaterialSheetInAnArbitraryFixedBlowupWindowHasUniformShortPaths
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold

/-- The larger spatial radius is chosen before the curvature bound. -/
theorem all_original_material_in_a_fixed_window_about_a_remote_unit_curvature_point_has_uniform_true_short_paths_if_curvature_is_bounded_on_one_larger_spatial_window_independent_of_that_bound
    (T:ℝ)(tp:0<T):
    ∃W>0,∀K>0,∃C J:ℝ,0<C ∧ 0<J ∧ ∀s:PaperSurface,∃B>0,∀b>0,∀p:s.carrier,
      let X:=fun w:s.carrier=>b • coordinateToEuclidean (s.position w)
      let Y:=fun w:s.carrier=>b • s.position w
      b*B+J≤‖X p‖ → 1≤ surfaceCurvatureScale Y p →
      (∀w:s.carrier,dist (X w) (X p)≤W → surfaceCurvatureScale Y w≤K) →
      ∀w:s.carrier,dist (X w) (X p)<T → HasShortPhysicalPath X p w C ∧ surfaceCurvatureScale Y w≤K:=by
  obtain ⟨P,Pp,merged⟩:=all_original_sheets_within_a_fixed_curvature_radius_enter_one_actual_component T tp
  let S:=cm4LemmaII21StabRadius P
  have sp:0<S:=cm4LemmaII21StabRadius_pos Pp
  refine ⟨P+2*S,by positivity,?_⟩
  intro K kp
  let C:=cm4LemmaII21Radius K P
  let r:=P+C+4*S+2
  have cp:0<C:=cm4LemmaII21Radius_pos K Pp
  have sp:0<S:=cm4LemmaII21StabRadius_pos Pp
  have rp:0<r:=by dsimp [r];linarith
  refine ⟨C,5*r,cp,by positivity,?_⟩
  intro s
  obtain ⟨B₁,b₁,first⟩:=merged s
  obtain ⟨B₂,b₂,disks⟩:=paper_dilated_centered_disks s
  refine ⟨max B₁ B₂,b₁.trans_le (le_max_left _ _),?_⟩
  intro b bp p X Y far cur cap w near
  have f₁:b*B₁+P≤‖X p‖:=by
    have h:=mul_le_mul_of_nonneg_left (le_max_left B₁ B₂) bp.le
    dsimp [r] at far;linarith
  have f₂:b*B₂+5*r≤‖X p‖:=by linarith [mul_le_mul_of_nonneg_left (le_max_right B₁ B₂) bp.le]
  obtain ⟨t,window,pin,d,_⟩:=disks b bp r rp p f₂
  let U:=X ⁻¹' ball (X p) P
  let V:=connectedComponentIn (X ⁻¹' ball (X p) t) p
  let Z:=fun u:s.carrier=>Y u-Y p
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  have disk:ThinSlabVerticalDisk s.carrier Z V (t/2) 2:=d
  have pin':p∈V:=pin
  have reg(u:s.carrier):RegularImmersionChart Y (chartAt ℂ u):=by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts u) bp 0
  have minimal(u:s.carrier):coordinateMeanCurvature (Y ∘ (chartAt ℂ u).symm) ((chartAt ℂ u) u)=0:=by
    simpa only [Y,comp_def,sub_zero] using coordinate_minimal_dilation_translation bp.ne' 0 (s.minimal u)
  have eqκ(u:s.carrier):surfaceCurvatureScale Z u=surfaceCurvatureScale Y u:=surfaceCurvatureScale_sub reg minimal p u
  have eq(u:s.carrier):(coordinateToEuclidean ∘ Z) u=X u-X p:=by simp only [X,Y,Z,comp_apply,map_sub,map_smul]
  have translate(u v:s.carrier):dist ((coordinateToEuclidean ∘ Z) u) ((coordinateToEuclidean ∘ Z) v)=dist (X u) (X v):=by rw [eq,eq,dist_sub_right]
  have physical{u v:s.carrier}{m:ℝ}(path:HasShortPhysicalPath (coordinateToEuclidean ∘ Z) u v m):HasShortPhysicalPath X u v m:=by
    simpa only [one_mul] using path.of_dist_scale (by norm_num:0<(1:ℝ)) (fun i j=>by rw [translate,one_mul])
  have p0:Z p=0:=sub_self _
  have hw:w∈connectedComponentIn U p:=first b bp p f₁ cur w near
  have inc:connectedComponentIn U p⊆V:=connectedComponentIn_mono p (preimage_mono (ball_subset_ball (by
    have h:=window.1;dsimp [r] at h;linarith:P≤t)))
  have lift:w∈connectedComponentIn (V∩U) p:=isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (show p∈U from mem_ball_self Pp))
    (show connectedComponentIn U p ⊆ V∩U from fun _ hu=>⟨inc hu,connectedComponentIn_subset U p hu⟩) hw
  have same:(coordinateToEuclidean ∘ Z) ⁻¹' ball ((coordinateToEuclidean ∘ Z) p) P=U:=by
    ext u;change dist _ _<P ↔ dist _ _<P;rw [translate]
  have room:dist (coordinateToEuclidean (Z p)) 0+C+4*S+1<2*(t/2):=by
    rw [p0,map_zero,dist_self,zero_add];have h:=window.1;dsimp [r] at h;linarith
  have result:=thin_slab_spatial_curvature_control_on_a_fixed_window_gives_a_true_short_path_to_each_point_in_the_smaller_connected_subball disk p pin' kp Pp room
    (fun u inside=>(eqκ u).trans_le (cap u ((translate u p) ▸ inside))) w
  rw [same] at result
  obtain ⟨path,bound⟩:=result lift
  exact ⟨physical path,(eqκ w).symm.trans_le bound⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_original_material_in_a_fixed_window_about_a_remote_unit_curvature_point_has_uniform_true_short_paths_if_curvature_is_bounded_on_one_larger_spatial_window_independent_of_that_bound
