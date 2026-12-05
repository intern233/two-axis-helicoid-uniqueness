import TwoAxisHelicoid.PaperGenuineCenteredLimitDisksWhoseCompactRimsAvoidOnePreconnectedPieceOfAnotherDiskCoverThatEntirePieceOnceTheyMeetItsInterior
import TwoAxisHelicoid.PaperAllActualOriginalNormalsNearEveryCurvatureRegularPointOfAnyCenteredGenuineLimitDiskConvergeLocallyToItsUnorientedTangentNormalWithoutAnAtlas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff Manifold
/-- A regular point has a fixed parameter neighborhood reached by the actual
component of every sufficiently close original seed in a prescribed window. -/
theorem CenteredOriginalLimitDisk.every_original_component_inside_one_prescribed_physical_window_through_a_near_center_mark_reaches_each_point_of_a_single_open_parameter_subdisk
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q b l)
    (finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i){u:ℂ}(iu:u∈ball (0:ℂ) Q.radius):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    let F:=coordinateToEuclidean ∘ Q.position
    (∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) (F u)<R → surfaceCurvatureScale (Y i) v≤B) →
    ∀W>0,∃h>0,ball u h⊆ball 0 Q.radius ∧ ∀v∈ball u h,dist (F v) (F u)<W/4 ∧
      ∀ε>0,∃η>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,dist (Z i p) (F u)<η →
        ∃w∈connectedComponentIn (Z i ⁻¹' ball (F u) W) p,dist (Z i w) (F v)<ε := by
  intro Y Z F ⟨R,rp,B,cap⟩ W op
  obtain ⟨δ,dp,ds,build⟩:=prescribed_moving_material_marks_are_the_original_centers_of_one_true_analytic_disk_with_chord_bounds_proportional_to_the_window_length
  let K:=max B 1
  have kp:0<K:=zero_lt_one.trans_le (le_max_right _ _)
  let r:=min (R/8) (min (W/8) (1/K))
  have pos:0<r:=lt_min (by positivity) (lt_min (by positivity) (one_div_pos.mpr kp))
  have rR:r≤R/8:=min_le_left _ _
  have rW:r≤W/8:=(min_le_right _ _).trans (min_le_left _ _)
  have small:r*K≤1:=(le_div_iff₀ kp).mp ((min_le_right _ _).trans (min_le_right _ _))
  let d:=min (W/4) (r*(δ/4))
  have de:0<d:=lt_min (by positivity) (mul_pos pos (div_pos dp (by norm_num)))
  have fc:ContinuousAt F u:=coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic u iu).continuousAt
  obtain ⟨h,he,hood⟩:=Metric.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds iu) (fc.preimage_mem_nhds (ball_mem_nhds (F u) de)))
  refine ⟨h,he,fun v hv=>(hood hv).1,?_⟩
  intro v iv
  refine ⟨(mem_ball.mp (hood iv).2).trans_le (min_le_left _ _),?_⟩
  intro ε ep
  apply uniform_physical_neighborhood_of_all_selected_points finer
  intro p cv
  obtain ⟨G,rad,at0,seed,chord⟩:=build s l q p b pos cv (by
    filter_upwards [cap,Metric.tendsto_nhds.mp cv (R/2) (half_pos rp)] with i bd pc
    refine ⟨bp i,?_⟩
    intro w close
    have near:=dist_triangle (Z i w) (Z i (p i)) (F u)
    exact (bd w (by linarith)).trans ((le_max_left _ _).trans ((le_div_iff₀ pos).mpr (by linarith only [small,mul_comm K r]))))
  let X:=coordinateToEuclidean ∘ G.position
  have dG:δ<G.radius:=rad.symm ▸ ds
  have rim(z:ℂ)(iz:z∈sphere (0:ℂ) δ)(a:ℂ)(ia:a∈ball u h):G.position z≠Q.position a:=by
    intro same
    have lo:=(chord z (sphere_subset_closedBall iz) 0 (mem_closedBall_self dp.le)).1
    rw [at0,same,mem_sphere.mp iz] at lo
    exact (lt_irrefl _ (lo.trans_lt ((mem_ball.mp (hood ia).2).trans_le (min_le_right _ _))))
  obtain ⟨z,iz,eq⟩:=G.reaches_a_whole_preconnected_piece_of_a_second_disk_if_its_compact_rim_is_disjoint bp Q dp dG (convex_ball u h).isPreconnected (fun a ha=>(hood ha).1) (mem_ball_self he) (surfaceCartesianEquiv.symm.injective at0.symm) rim v iv
  let V:=closedBall (0:ℂ) δ
  have sub:V⊆ball 0 G.radius:=closedBall_subset_ball dG
  have us:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) δ)).mp ((coordinateToEuclidean.uniformContinuous.comp_tendstoLocallyUniformlyOn G.values).mono sub)
  have reach:Tendsto (fun i=>Z i (G.parameter i z)) (l:Filter ℕ) (𝓝 (F v)):=by
    rw [show F v=coordinateToEuclidean (G.position z) from congrArg coordinateToEuclidean eq.symm]
    exact coordinateToEuclidean.continuous.continuousAt.tendsto.comp (G.values.tendsto_at (sub (ball_subset_closedBall iz)))
  filter_upwards [seed,Metric.tendstoUniformlyOn_iff.mp us (W/2) (half_pos op),Metric.tendsto_nhds.mp reach ε ep] with i st approx ending
  refine ⟨G.parameter i z,?_,ending⟩
  have cont:ContinuousOn (G.parameter i) V:=by
    intro w hw
    have cc:ContinuousAt (Y i ∘ G.parameter i) w:=(G.differentiable i w (sub hw)).continuousAt
    exact ((centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (bp i)).isEmbedding.continuousAt_iff.mpr cc).continuousWithinAt
  have inside:G.parameter i '' V⊆Z i ⁻¹' ball (F u) W:=by
    rintro _ ⟨a,ia,rfl⟩
    have e:dist (X a) (Z i (G.parameter i a))<W/2:=approx a ia
    have l:=(chord a ia 0 (mem_closedBall_self dp.le)).2
    rw [at0] at l
    have d1:=mem_closedBall.mp ia
    have lim:dist (X a) (F u)≤r:=l.trans (by nlinarith only [mul_le_mul_of_nonneg_left (show 20*dist a 0≤1 by linarith only [d1,ds]) pos.le])
    exact mem_ball.mpr ((dist_triangle (Z i (G.parameter i a)) (X a) (F u)).trans_lt (by rw [dist_comm (Z i (G.parameter i a))];linarith only [e,lim,rW,op]))
  apply ((convex_closedBall (0:ℂ) δ).isPreconnected.image _ cont).subset_connectedComponentIn _ inside
  · exact ⟨z,ball_subset_closedBall iz,rfl⟩
  · exact ⟨0,mem_closedBall_self dp.le,st⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.every_original_component_inside_one_prescribed_physical_window_through_a_near_center_mark_reaches_each_point_of_a_single_open_parameter_subdisk
