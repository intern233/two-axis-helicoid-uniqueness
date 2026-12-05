import TwoAxisHelicoid.PaperEveryOriginalUnmarkedEmbeddedMinimalPuncturedTorusHasOneFixedPlaneDirectionAtAllScalesAndItsEntireCentralPlaneIsPhysicallySampledInBothPositionAndNormal
import TwoAxisHelicoid.PaperOnEveryOriginalUnmarkedSurfaceAllPointsInAnyFixedBoundedRescaledWindowStrictlyAboveAPositiveOrZeroHeightFloorAreInOneTrueOriginalSuperlevelComponentAtEveryLargeScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

theorem every_nonempty_open_spatial_ball_contains_actual_rescaled_original_material_at_every_sufficiently_far_scale_of_each_unmarked_punctured_torus
    (s:PaperSurface)(x:E3)(r:ℝ)(rp:0<r):
    let X:=coordinateToEuclidean ∘ s.position
    ∃δ>0,∀a∈Ioo (0:ℝ) δ,∃p:s.carrier,a • X p∈ball x r:=by
  intro X
  obtain ⟨N,m,normal,mu,fixed⟩:=every_original_embedded_minimal_punctured_torus_has_an_actual_geometric_unit_normal_and_a_fixed_central_plane_sampled_at_all_scales_in_position_and_normal s
  have choice:=a_fixed_unit_plane_physically_sampled_at_all_scales_is_itself_a_constant_choice_of_the_original_sampled_plane _ _ mu fixed
  by_contra! bad
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep(i:ℕ):0<e i:=by dsimp [e];positivity
  choose a ap miss using fun i:ℕ=>bad (e i) (ep i)
  have sh:Tendsto a atTop (𝓝 0):=squeeze_zero (fun i=>(ap i).1.le) (fun i=>(ap i).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨f,_,⟨D⟩⟩:=exists_raw_end_limit_on_subsequence s a (fun i=>(ap i).1) sh
  have flat:=D.every_cluster_of_the_moving_sampled_unit_normals_of_an_unmarked_original_surface_gives_its_actual_central_plane normal choice tendsto_const_nhds
  have all:=D.every_unmarked_raw_end_limit_fills_space_and_its_one_entire_curvature_column_is_a_proper_bilipschitz_graph_over_all_real_heights flat
  obtain ⟨i,p,hit⟩:=(D.hits x (all.1 ▸ mem_univ x) (ball x r) (ball_mem_nhds x rp)).exists
  exact miss (f i) p hit

/-- At every sufficiently large height scale there is a true material
mark of comparable positive height in a bounded axial cone. No physical
straight axis or symmetry is assumed. -/
theorem every_unmarked_original_surface_has_material_of_comparable_positive_height_within_three_times_each_large_radius_along_any_unit_direction
    (s:PaperSurface){m:E3}(mu:‖m‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    ∃T>0,∀t:ℝ,T≤t → ∃p:s.carrier,t ≤ inner ℝ (X p) m ∧ ‖X p‖≤3*t:=by
  intro X
  obtain ⟨δ,dp,pick⟩:=every_nonempty_open_spatial_ball_contains_actual_rescaled_original_material_at_every_sufficiently_far_scale_of_each_unmarked_punctured_torus s ((2:ℝ) • m) 1 one_pos
  refine ⟨2/δ,by positivity,?_⟩
  intro t far
  have tp:0<t:=(by positivity : 0<2/δ).trans_le far
  have less:t⁻¹<δ:=by
    rw [inv_lt_iff_one_lt_mul₀ tp]
    nlinarith only [(div_le_iff₀ dp).mp far,show δ*t=t*δ by ring]
  obtain ⟨p,near⟩:=pick t⁻¹ ⟨inv_pos.mpr tp,less⟩
  let y:=t⁻¹ • X p
  have dist:‖y-(2:ℝ) • m‖<1:=by simpa only [mem_ball,dist_eq_norm] using near
  have center:inner ℝ ((2:ℝ) • m) m=2:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,mu];norm_num
  have dot:=abs_real_inner_le_norm (y-(2:ℝ) • m) m
  have dot':|inner ℝ y m-2|<1:=by simpa only [inner_sub_left,center,mu,mul_one] using dot.trans_lt (by simpa [mu] using dist)
  have normy:‖y‖≤3:=by
    have e:=norm_add_le (y-(2:ℝ) • m) ((2:ℝ) • m)
    have norm2:‖(2:ℝ) • m‖=2:=by rw [norm_smul,mu,Real.norm_of_nonneg (by norm_num : 0≤(2:ℝ)),mul_one]
    rw [sub_add_cancel,norm2] at e
    linarith only [dist,e]
  have back:t • y=X p:=by dsimp only [y];rw [smul_smul,mul_inv_cancel₀ tp.ne',one_smul]
  refine ⟨p,?_,?_⟩
  · rw [←back,real_inner_smul_left]
    have one:1 ≤ inner ℝ y m:=by linarith only [(abs_lt.mp dot').1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left one tp.le
  · rw [←back,norm_smul,Real.norm_of_nonneg tp.le,mul_comm 3 t]
    exact mul_le_mul_of_nonneg_left normy tp.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonempty_open_spatial_ball_contains_actual_rescaled_original_material_at_every_sufficiently_far_scale_of_each_unmarked_punctured_torus
#print axioms TwoAxisHelicoid.Paper.every_unmarked_original_surface_has_material_of_comparable_positive_height_within_three_times_each_large_radius_along_any_unit_direction
