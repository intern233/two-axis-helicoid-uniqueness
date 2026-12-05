import TwoAxisHelicoid.PaperUniformStrongLocalMaterialChordArcAtCurvatureScaleForcesAnEntireSingleActualTangentGraphAroundEveryMaterialPointInEachBoundedWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- For a true graph over the tangent plane, the tangential projection of the physical
derivative is its parameter derivative. The error in its speed is quadratic in the graph
radius by the curvature bound on its moving normal. -/
theorem a_true_unit_curvature_tangent_graph_has_spatial_speed_at_most_one_plus_one_hundred_twenty_eight_times_squared_projected_radius
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]{Y:M→Fin 3→ℝ}{N:M→E3}{p:M}{r:ℝ}
    (G:UniformTangentGraph Y N p 2 r)(un:‖N p‖=1)(emb:IsEmbedding Y)
    (reg:∀w,RegularImmersionChart Y (chartAt ℂ w))
    (orth:∀w v,inner ℝ (coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) v)) (N w)=0)
    {z:ℂ}(inside:z∈ball 0 r)(v:ℂ):
    ‖fderiv ℝ (G.complexPosition un) z v‖≤(1+128*‖z‖^2)*‖v‖:=by
  let H:=G.complexPosition un
  let A:=fderiv ℝ H z v
  let n:=N p
  let e:=normalReferencePlaneCoordinates un
  let π:=(normalReferencePlane n).orthogonalProjectionOnto
  have localEq:(fun w=>π (H w-coordinateToEuclidean (Y p)))=ᶠ[𝓝 z] e:=by
    filter_upwards [isOpen_ball.mem_nhds inside] with w hw
    exact G.projection _ ((normalReferencePlaneCoordinates_ball un).mpr hw)
  have der:=(π.hasFDerivAt.comp z (((G.complexPosition_smooth un inside).differentiableAt (by simp)).hasFDerivAt.sub_const (coordinateToEuclidean (Y p)))).congr_of_eventuallyEq localEq.symm
  have proj:π A=e v:=DFunLike.congr_fun (der.unique e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt) v
  have pn:‖projectedTangentVelocity A n‖=‖v‖:=by
    have eq':‖π A‖=‖v‖:=by rw [proj,e.norm_map]
    change ‖((normalReferencePlane n).orthogonalProjectionOnto A:E3)‖=_ at eq'
    rwa [normalReferencePlane_projection un,fixedNormalProjection_apply] at eq'
  have sq:‖A‖^2=‖v‖^2+(inner ℝ A n)^2:=by
    have h:‖projectedTangentVelocity A n‖^2=‖A‖^2-(inner ℝ A n)^2:=by
      rw [projectedTangentVelocity,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,un,mul_one,sq_abs]
      ring
    rw [pn] at h
    linarith
  have dir:=G.complexPosition_tangent un emb reg orth inside v
  change inner ℝ A (N (G.complexParameter un z))=0 at dir
  have tilt:‖n-N (G.complexParameter un z)‖≤8*‖z‖:=by
    have h:=G.normal_change (e z) ((normalReferencePlaneCoordinates_ball un).mpr inside)
    change ‖N (G.complexParameter un z)-n‖≤4*2*‖e z‖ at h
    rw [e.norm_map,norm_sub_rev] at h
    linarith only [h]
  have slope:|inner ℝ A n|≤16*‖z‖*‖v‖:=by
    have h:=abs_real_inner_le_norm A (n-N (G.complexParameter un z))
    rw [inner_sub_right,dir,sub_zero] at h
    have b:=mul_le_mul (G.complexPosition_speed un inside v) tilt (norm_nonneg _) (by positivity:0≤2*‖v‖)
    exact h.trans (b.trans_eq (by ring))
  have sqs:=pow_le_pow_left₀ (abs_nonneg _) slope 2
  rw [sq_abs] at sqs
  have rhs:0≤(1+128*‖z‖^2)*‖v‖:=by positivity
  have bs:‖A‖^2≤((1+128*‖z‖^2)*‖v‖)^2:=by
    rw [sq]
    nlinarith only [sqs,sq_nonneg (128*‖z‖^2*‖v‖)]
  exact (sq_le_sq₀ (norm_nonneg _) rhs).mp bs

/-- The actual center and any point of a bounded-curvature tangent graph are joined on
the original material by a path with a cubic upper error in the spatial chord. -/
theorem a_material_tangent_graph_joins_its_center_to_any_original_sample_with_physical_speed_at_most_chord_plus_one_hundred_twenty_eight_chord_cubed
    (s:PaperSurface){b:ℝ}(bp:0<b){N:s.carrier→E3}{p:s.carrier}{r:ℝ}
    (G:UniformTangentGraph (fun w=>b • s.position w) N p 2 r)(un:‖N p‖=1)
    (orth:∀w v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) v)) (N w)=0)
    {z:ℂ}(inside:z∈ball 0 r):
    let W:=fun w:s.carrier=>b • coordinateToEuclidean (s.position w)
    let d:=dist (W (G.complexParameter un z)) (W p)
    HasShortPhysicalPath W p (G.complexParameter un z) (d+128*d^3):=by
  intro W d
  let Y:=fun w:s.carrier=>b • s.position w
  have emb:IsEmbedding Y:=(Homeomorph.smulOfNeZero b bp.ne').isEmbedding.comp s.closedEmbedding.isEmbedding
  have reg:∀w,RegularImmersionChart Y (chartAt ℂ w):=fun w=>by simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) bp 0
  have tangent(w:s.carrier)(v:ℂ):inner ℝ (coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) v)) (N w)=0:=by
    simpa only [sub_zero] using positive_surface_dilation_normal s.regular_charts orth b 0 w v
  let K:=closedBall (0:ℂ) ‖z‖
  have sub:K⊆ball 0 r:=closedBall_subset_ball (mem_ball_zero_iff.mp inside)
  have iz:z∈K:=mem_closedBall_zero_iff.mpr le_rfl
  have z0:(0:ℂ)∈K:=mem_closedBall_self (norm_nonneg z)
  let L:=1+128*‖z‖^2
  have lp:0≤L:=by dsimp only [L];positivity
  have eq(u:ℂ):G.complexPosition un u=W (G.complexParameter un u):=map_smul _ _ _
  have lip(u:ℂ)(iu:u∈K)(v:ℂ)(iv:v∈K):dist (W (G.complexParameter un u)) (W (G.complexParameter un v))≤L*dist u v:=by
    rw [←eq,←eq,dist_eq_norm,dist_eq_norm]
    apply (convex_closedBall (0:ℂ) ‖z‖).norm_image_sub_le_of_norm_fderiv_le (fun t ht=>(G.complexPosition_smooth un (sub ht)).differentiableAt (by simp)) _ iv iu
    intro t ht
    apply ContinuousLinearMap.opNorm_le_bound _ lp
    intro v
    apply (a_true_unit_curvature_tangent_graph_has_spatial_speed_at_most_one_plus_one_hundred_twenty_eight_times_squared_projected_radius G un emb reg tangent (sub ht) v).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    dsimp only [L]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg t) (mem_closedBall_zero_iff.mp ht) 2]
  have cf:ContinuousOn (G.complexParameter un) K:=G.continuous.comp (normalReferencePlaneCoordinates un).continuous.continuousOn (fun t ht=>(normalReferencePlaneCoordinates_ball un).mpr (sub ht))
  have path:=a_convex_physical_material_chart_bounds_short_material_paths_between_all_parameter_points W (G.complexParameter un) (convex_closedBall (0:ℂ) ‖z‖) cf lp lip 0 z0 z iz
  rw [G.complexParameter_zero,dist_zero_left] at path
  have nn:0≤d:=dist_nonneg
  have low:= (actual_tangent_graph_chord_and_quadratic_remainder G un (by norm_num) (sub z0) inside).1
  rw [sub_zero,←dist_eq_norm,eq,eq,G.complexParameter_zero] at low
  change ‖z‖≤d at low
  apply path.mono
  dsimp only [L]
  nlinarith only [low,pow_le_pow_left₀ (norm_nonneg z) low 3]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_unit_curvature_tangent_graph_has_spatial_speed_at_most_one_plus_one_hundred_twenty_eight_times_squared_projected_radius
#print axioms TwoAxisHelicoid.Paper.a_material_tangent_graph_joins_its_center_to_any_original_sample_with_physical_speed_at_most_chord_plus_one_hundred_twenty_eight_chord_cubed
