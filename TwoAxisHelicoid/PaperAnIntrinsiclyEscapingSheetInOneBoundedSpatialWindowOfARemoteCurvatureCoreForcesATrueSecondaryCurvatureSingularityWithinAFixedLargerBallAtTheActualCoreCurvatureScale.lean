import TwoAxisHelicoid.PaperAroundAnyRemoteGenuineUnitCurvaturePointAllOriginalSheetsInAPrescribedBallHaveShortPathsUnderCurvatureControlOnOneFixedLargerSpatialWindowIndependentOfTheSizeOfThatBound
import TwoAxisHelicoid.PaperTheComplementOfTheGenuineCurvatureConcentrationSetOfAnyTranslatedSecondaryZoomHasUniformTrueAllMaterialCurvatureBoundsOnANeighborhoodOfEachCompactSubset
set_option maxHeartbeats 700000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Escape of an actual sheet in one fixed spatial window forces a
genuine secondary concentration, because the spatial radius used to
obtain short paths is fixed before any curvature bound is chosen. -/
theorem an_original_sheet_escaping_all_intrinsic_windows_but_remaining_in_one_bounded_spatial_window_of_a_remote_curvature_core_forces_a_genuine_secondary_concentration_in_a_fixed_larger_ball {T:ℝ}(tp:0<T):
    ∃W>0,∀(s:PaperSurface)(l:Ultrafilter ℕ){a:ℕ→ℝ}(p q:ℕ→s.carrier){w:E3},w≠0→
    (∀i,0<a i)→Tendsto a (l:Filter ℕ) (𝓝 0)→
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let c:=fun i=>κ i (p i)
    Tendsto (fun i=>X i (p i)) (l:Filter ℕ) (𝓝 w)→Tendsto c (l:Filter ℕ) atTop→
    (∀ᶠ i in (l:Filter ℕ),dist (X i (q i)) (X i (p i))*c i≤T)→
    (∀M>0,∀ᶠ i in (l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i))→
    ∃x∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) (fun i=>X i (p i)) (l:Filter ℕ),‖x‖≤W := by
  classical
  obtain ⟨W,wp,tests⟩:=all_original_material_in_a_fixed_window_about_a_remote_unit_curvature_point_has_uniform_true_short_paths_if_curvature_is_bounded_on_one_larger_spatial_window_independent_of_that_bound (T+1) (by positivity)
  refine ⟨W,wp,?_⟩
  intro s l a p q w nz ap az X κ c pw grow window far
  let t:=fun i=>(c i)⁻¹
  let o:=fun i=>X i (p i)
  let S:=ActualSecondaryCurvatureConcentrations s a t o (l:Filter ℕ)
  by_contra no
  have empty:∀x∈closedBall (0:E3) W,x∉S:=fun x hx hit=>no ⟨x,hit,mem_closedBall_zero_iff.mp hx⟩
  obtain ⟨U,_,sub,H,hp,cap⟩:=every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound s a t o l (isCompact_closedBall 0 W) empty
  obtain ⟨C,J,cp,_,all⟩:=tests H hp
  obtain ⟨B,_,use⟩:=all s
  have near:Tendsto (fun i=>a i*B+J/c i) (l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul,add_zero] using (az.mul_const B).add (tendsto_const_nhds.div_atTop grow)
  have room:∀ᶠ i in (l:Filter ℕ),a i*B+J/c i≤‖X i (p i)‖:=(near.eventually_lt pw.norm (norm_pos_iff.mpr nz)).mono fun _ f=>f.le
  have impossible:∀ᶠ i in (l:Filter ℕ),False:=by
    filter_upwards [cap,grow.eventually_gt_atTop 0,window,far C cp,room] with i bound ci small escape funds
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
    have bounded(u:s.carrier)(inside:dist (Z u) (Z (p i))≤W):μ u≤H:=by
      apply (curve u).trans_le
      apply bound u
      apply sub
      rw [mem_closedBall_zero_iff]
      change ‖((c i)⁻¹)⁻¹ • (X i u-X i (p i))‖≤W
      rwa [inv_inv,norm_smul,Real.norm_of_nonneg ci.le,←dist_eq_norm,←length]
    have inBall:dist (Z (q i)) (Z (p i))<T+1:=by rw [length,mul_comm];linarith only [small]
    have reach:HasShortPhysicalPath Z (p i) (q i) C:=(use b bp (p i) farEnough one bounded (q i) inBall).1
    have inv(u v:s.carrier):dist (X i u) (X i v)=(c i)⁻¹*dist (Z u) (Z v):=by rw [length,←mul_assoc,inv_mul_cancel₀ ci.ne',one_mul]
    exact escape (by simpa only [div_eq_inv_mul] using reach.of_dist_scale (inv_pos.mpr ci) inv)
  exact impossible.exists.elim (fun _ f=>f)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_original_sheet_escaping_all_intrinsic_windows_but_remaining_in_one_bounded_spatial_window_of_a_remote_curvature_core_forces_a_genuine_secondary_concentration_in_a_fixed_larger_ball
