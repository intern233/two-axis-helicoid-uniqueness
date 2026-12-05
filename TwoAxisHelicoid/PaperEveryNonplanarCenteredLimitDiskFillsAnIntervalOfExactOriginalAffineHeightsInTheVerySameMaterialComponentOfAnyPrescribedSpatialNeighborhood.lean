import TwoAxisHelicoid.PaperEveryTrueSecondaryLimitDiskIsOneEntireSingularHorizontalLevelOrStaysInASingleRegularHeightGapAndCrossesBothSidesOfEveryAffinePlaneThroughEachOfItsValues
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- This holds at critical as well as transverse parameters. Every nearby
real height is attained by the actual approximants in the prescribed spatial
window, on the original common-index disk. -/
theorem a_nonconstant_affine_height_germ_of_a_true_centered_disk_fills_all_nearby_exact_original_heights_in_the_very_same_material_component_of_every_spatial_neighborhood
    {s:PaperSurface}{p:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s p b l)(bp:∀i,0<b i)(m:E3)
    (nonflat:¬HasCenteredOriginalFlatGerm s p b l m (inner ℝ m (coordinateToEuclidean (Q.position 0))) (coordinateToEuclidean (Q.position 0))):
    let H:=innerSL ℝ m
    let x:=coordinateToEuclidean (Q.position 0)
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) q)
    ∀{V:Set E3},V∈𝓝 x→∃ε>0,∀ᶠ i in (l:Filter ℕ),∀h∈ball (H x) ε,∃q∈connectedComponentIn ((Z i) ⁻¹' V) (Q.parameter i 0), H (Z i q)=h := by
  intro H x Z V vx
  let U:=ball (0:ℂ) Q.radius
  let P:=coordinateToEuclidean ∘ Q.position
  let F:=H ∘ P
  have z0:(0:ℂ)∈U:=mem_ball_self Q.positive
  have pc:ContinuousAt P 0:=coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic 0 z0).continuousAt
  have ctr:P 0=x:=rfl
  obtain ⟨R,Rp,inside⟩:=Metric.mem_nhds_iff.mp vx
  have small:∀ᶠ z in 𝓝 (0:ℂ),dist (P z) x<R/3:=by simpa only [ctr] using Metric.tendsto_nhds.mp pc (R/3) (by positivity)
  obtain ⟨s₀,sp,rang⟩:=Metric.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds z0) small)
  let d:=s₀/2
  have dp:0<d:=half_pos sp
  have domain:closedBall (0:ℂ) d⊆ball 0 s₀:=closedBall_subset_ball (by change s₀/2<s₀;linarith)
  have du:closedBall (0:ℂ) d⊆U:=fun _ hz=>(rang (domain hz)).1
  have neg:∃ u∈ball (0:ℂ) d,F u<F 0:=by
    by_contra! h
    have min:IsLocalMin F 0:=by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self dp:(0:ℂ)∈ball 0 d)] with z hz
      exact h z hz
    exact nonflat (Q.a_local_height_extremum_gives_an_actual_planar_germ m z0 (Or.inl min))
  have pos:∃ v∈ball (0:ℂ) d,F 0<F v:=by
    by_contra! h
    have max:IsLocalMax F 0:=by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self dp:(0:ℂ)∈ball 0 d)] with z hz
      exact h z hz
    exact nonflat (Q.a_local_height_extremum_gives_an_actual_planar_germ m z0 (Or.inr max))
  obtain ⟨u,ud,lo⟩:=neg
  obtain ⟨v,vd,hi⟩:=pos
  have fc:F 0=H x:=congrArg H ctr
  rw [fc] at lo hi
  let ε:=min ((H x-F u)/3) ((F v-H x)/3)
  have ep:0<ε:=lt_min (div_pos (sub_pos.mpr lo) (by norm_num)) (div_pos (sub_pos.mpr hi) (by norm_num))
  let X (j:ℕ)(z:ℂ):=coordinateToEuclidean (centeredCurvatureDilation s.position (p j) (b j) (Q.parameter j z))
  have values:TendstoUniformlyOn X P (l:Filter ℕ) (closedBall 0 d):=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) d)).mp
      ((coordinateToEuclidean.uniformContinuous.comp_tendstoLocallyUniformlyOn Q.values).mono du)
  have heights:TendstoUniformlyOn (fun j=>H ∘ X j) F (l:Filter ℕ) (closedBall 0 d):=H.uniformContinuous.comp_tendstoUniformlyOn values
  refine ⟨ε,ep,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp values (R/3) (by positivity),Metric.tendstoUniformlyOn_iff.mp heights ε ep] with j close approx
  intro t ht
  let G:=H ∘ X j
  have cg:ContinuousOn G (closedBall 0 d):=fun z hz=>(H.continuous.continuousAt.comp
    (coordinateToEuclidean.continuous.continuousAt.comp (Q.differentiable j z (du hz)).continuousAt)).continuousWithinAt
  have au:dist (F u) (G u)<ε:=approx u (ball_subset_closedBall ud)
  have av:dist (F v) (G v)<ε:=approx v (ball_subset_closedBall vd)
  have at':dist t (H x)<ε:=mem_ball.mp ht
  rw [Real.dist_eq,abs_lt] at au av at'
  have between:t∈Icc (G u) (G v):=by
    constructor
    · linarith only [au.1,at'.1,show ε≤(H x-F u)/3 from min_le_left _ _,ep]
    · linarith only [av.2,at'.2,show ε≤(F v-H x)/3 from min_le_right _ _,ep]
  obtain ⟨z,zd,hit⟩:=(convex_closedBall (0:ℂ) d).isPreconnected.intermediate_value (ball_subset_closedBall ud) (ball_subset_closedBall vd) cg between
  have point(y:ℂ)(yd:y∈closedBall (0:ℂ) d):X j y∈V:=by
    have cr:dist (P y) (X j y)<R/3:=close y yd
    have cn:dist (P y) x<R/3:=(rang (domain yd)).2
    apply inside
    rw [mem_ball,dist_comm (X j y) x]
    rw [dist_comm (P y) x] at cn
    linarith [dist_triangle x (P y) (X j y)]
  have cont:ContinuousOn (Q.parameter j) (closedBall (0:ℂ) d):=by
    apply (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p j) (bp j)).isEmbedding.continuousOn_iff.mpr
    exact fun y hy=>(Q.differentiable j y (du hy)).continuousAt.continuousWithinAt
  have pre:=((convex_closedBall (0:ℂ) d).isPreconnected.image _ cont)
  refine ⟨Q.parameter j z,pre.subset_connectedComponentIn
    (mem_image_of_mem _ (mem_closedBall_self dp.le)) (fun _ ⟨y,hy,eq⟩=>eq ▸ point y hy) (mem_image_of_mem _ zd),?_⟩
  simpa only [G,X,Function.comp_apply,map_smul] using hit

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonconstant_affine_height_germ_of_a_true_centered_disk_fills_all_nearby_exact_original_heights_in_the_very_same_material_component_of_every_spatial_neighborhood
