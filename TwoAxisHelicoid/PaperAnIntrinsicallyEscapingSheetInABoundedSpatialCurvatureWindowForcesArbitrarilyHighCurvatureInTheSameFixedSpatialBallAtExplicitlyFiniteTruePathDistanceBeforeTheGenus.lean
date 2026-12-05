import TwoAxisHelicoid.PaperAtARemoteOriginalUnitCurvatureCoreAllSheetsInABoundedWindowHaveUniformShortPathsIfTheIntersectionOfOneFixedSpatialBallAndOneFiniteTrueIntrinsicBallHasBoundedCurvature
set_option maxHeartbeats 750000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- High curvature forced by intrinsic escape is carried by genuinely
accessible material in the same fixed spatial ball. Its path budget
may depend on the chosen height of the curvature threshold. -/
theorem an_intrinsically_escaping_original_sheet_in_a_bounded_spatial_window_forces_each_prescribed_curvature_threshold_in_the_same_fixed_ball_with_a_finite_true_path_budget_determined_before_the_material_sequence {T:ℝ}(tp:0<T):
    ∃W>0,∀H>0,∃M>0,∀(s:PaperSurface)(l:Ultrafilter ℕ){a:ℕ→ℝ}(p q:ℕ→s.carrier){w:E3},w≠0→
    (∀i,0<a i)→Tendsto a (l:Filter ℕ) (𝓝 0)→
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let c:=fun i=>κ i (p i)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-X i (p i))
    Tendsto (fun i=>X i (p i)) (l:Filter ℕ) (𝓝 w)→Tendsto c (l:Filter ℕ) atTop→
    (∀ᶠ i in (l:Filter ℕ),dist (X i (q i)) (X i (p i))*c i≤T)→
    (∀L>0,∀ᶠ i in (l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (L/c i))→
    ∀ᶠ i in (l:Filter ℕ),∃u:s.carrier,‖Z i u‖≤W ∧ HasShortPhysicalPath (X i) (p i) u (M/c i) ∧ H<(c i)⁻¹*κ i u := by
  obtain ⟨W,wp,tests⟩:=at_a_remote_curvature_core_bounded_curvature_in_the_intersection_of_one_fixed_spatial_window_and_a_finite_true_intrinsic_window_forces_true_short_paths_to_all_original_sheets_in_the_smaller_ball (T+1) (by positivity)
  refine ⟨W,wp,?_⟩
  intro H hp
  obtain ⟨C,J,cp,_,all⟩:=tests H hp
  refine ⟨C+1,by positivity,?_⟩
  intro s l a p q w nz ap az X κ c F pw grow window far
  obtain ⟨B,_,use⟩:=all s
  have near:Tendsto (fun i=>a i*B+J/c i) (l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul,add_zero] using (az.mul_const B).add (tendsto_const_nhds.div_atTop grow)
  have room:∀ᶠ i in (l:Filter ℕ),a i*B+J/c i≤‖X i (p i)‖:=(near.eventually_lt pw.norm (norm_pos_iff.mpr nz)).mono fun _ g=>g.le
  filter_upwards [grow.eventually_gt_atTop 0,window,far C cp,room] with i ci small escape funds
  by_contra! no
  let b:=c i*a i
  have bp:0<b:=mul_pos ci (ap i)
  let Z:=fun u:s.carrier=>b • coordinateToEuclidean (s.position u)
  let μ:=surfaceCurvatureScale (fun u=>b • s.position u)
  have scale(v:s.carrier):Z v=c i • X i v:=by simp only [Z,b,X,smul_smul]
  have length(u v:s.carrier):dist (Z u) (Z v)=c i*dist (X i u) (X i v):=by rw [scale,scale,dist_smul₀,Real.norm_of_nonneg ci.le]
  have curve(u:s.carrier):μ u=(c i)⁻¹*κ i u:=by
    have big:=positive_surface_dilation_curvature s.regular_charts s.minimal bp 0 u
    have little:=positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 u
    simp only [sub_zero] at big little
    dsimp only [μ,κ]
    rw [big,little]
    dsimp only [b];field_simp [ci.ne',(ap i).ne']
  have farEnough:b*B+J≤‖Z (p i)‖:=by
    rw [scale,norm_smul,Real.norm_of_nonneg ci.le]
    have p:=mul_le_mul_of_nonneg_left funds ci.le
    rw [mul_add,mul_div_cancel₀ _ ci.ne'] at p
    simpa only [b,mul_assoc] using p
  have one:1≤μ (p i):=(curve _).symm ▸ (inv_mul_cancel₀ ci.ne').ge
  have inv(u v:s.carrier):dist (X i u) (X i v)=(c i)⁻¹*dist (Z u) (Z v):=by rw [length,←mul_assoc,inv_mul_cancel₀ ci.ne',one_mul]
  have bounded(u:s.carrier)(path:HasShortPhysicalPath Z (p i) u (C+1))(inside:dist (Z u) (Z (p i))≤W):μ u≤H:=by
    apply (curve u).trans_le
    apply no u
    · change ‖c i • (X i u-X i (p i))‖≤W
      rwa [norm_smul,Real.norm_of_nonneg ci.le,←dist_eq_norm,←length]
    · simpa only [div_eq_inv_mul] using path.of_dist_scale (inv_pos.mpr ci) inv
  have inBall:dist (Z (q i)) (Z (p i))<T+1:=by rw [length,mul_comm];linarith only [small]
  have reach:HasShortPhysicalPath Z (p i) (q i) C:=(use b bp (p i) farEnough one bounded (q i) inBall).1
  exact escape (by simpa only [div_eq_inv_mul] using reach.of_dist_scale (inv_pos.mpr ci) inv)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_intrinsically_escaping_original_sheet_in_a_bounded_spatial_window_forces_each_prescribed_curvature_threshold_in_the_same_fixed_ball_with_a_finite_true_path_budget_determined_before_the_material_sequence
