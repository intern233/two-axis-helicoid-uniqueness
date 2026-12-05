import TwoAxisHelicoid.PaperOneFixedDoubleConeBoundOfEachUnmarkedOriginalSurfaceControlsAllSecantsOfItsActualCurvatureColumnsAtEveryScaleAndForEveryTruePlaneNormal
import TwoAxisHelicoid.PaperOnAnUnmarkedOriginalSurfaceEveryChoiceOfPhysicallySampledCentralPlaneNormalsVariesArbitrarilyLittleAcrossEveryUniformlyBoundedRatioOfSufficientlyLargeSpatialScales

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

private theorem hot_material_limit_mem {s:PaperSurface} {a:ℕ→ℝ} (D:RawEndLimit s a) (q:ℕ→s.carrier)
    {x:E3} (xc:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (D.l:Filter ℕ) (𝓝 x))
    (unbounded:Tendsto (fun i=>surfaceCurvatureScale s.position (q i)/a i) (D.l:Filter ℕ) atTop):x∈D.P := by
  by_contra miss
  obtain ⟨V,nv,B,cap⟩:=D.regular x miss
  have inV:∀ᶠ i in (D.l:Filter ℕ),a i • coordinateToEuclidean (s.position (q i))∈V := xc nv
  obtain ⟨i,vi,large,bd⟩:=(inV.and ((unbounded.eventually_gt_atTop B).and (D.finer cap))).exists
  have upper:=bd (q i) vi
  have scale:=positive_surface_dilation_curvature s.regular_charts s.minimal (D.atlas.positive i) 0 (q i)
  rw [show surfaceCurvatureScale (fun q=>a i • s.position q) (q i)=surfaceCurvatureScale s.position (q i)/a i by simpa only [sub_zero] using scale] at upper
  exact large.not_ge upper

/-- At any sufficiently far observation scale, the secant between any two
sufficiently curved actual material points inside the window is steep in its
actual moving central frame, up to the prescribed spatial resolution.
The cone aperture is independent of the window, its resolution and scale. -/
theorem all_pairs_of_sufficiently_curved_material_marks_in_a_bounded_rescaled_window_on_the_original_unmarked_surface_obey_one_uniform_spatial_cone_bound_up_to_any_prescribed_resolution
    (s:PaperSurface) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3} (choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u):
    let X:=coordinateToEuclidean ∘ s.position
    ∃C:ℝ,1≤C ∧ ∀R:ℝ,∀ε>0,∃δ>0,∃B>0,∀a∈Ioo (0:ℝ) δ,∀p q:s.carrier,
      ‖a • X p‖≤R → ‖a • X q‖≤R → B*a<surfaceCurvatureScale s.position p → B*a<surfaceCurvatureScale s.position q →
      dist (a • X p) (a • X q)≤C*|inner ℝ (a • X p-a • X q) (u a)|+ε := by
  intro X
  obtain ⟨C,c1,cone⟩:=the_entire_genuine_curvature_columns_of_all_raw_blowdowns_of_one_unmarked_original_surface_obey_one_uniform_two_point_spatial_cone_bound s
  refine ⟨C,c1,?_⟩
  intro R ε ep
  by_contra! bad
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  let k(i:ℕ):ℝ:=(i:ℝ)+1
  have ep'(i:ℕ):0<e i := by dsimp [e];positivity
  have kp(i:ℕ):0<k i := by dsimp [k];positivity
  choose a ab p q pR qR pHot qHot far using fun i:ℕ=>bad (e i) (ep' i) (k i) (kp i)
  have ap(i:ℕ):0<a i := (ab i).1
  have ez:Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have sh:Tendsto a atTop (𝓝 0) := squeeze_zero (fun i=>(ap i).le) (fun i=>(ab i).2.le) ez
  obtain ⟨f,inc,⟨D⟩⟩:=exists_raw_end_limit_on_subsequence s a ap sh
  let v:=fun i=>u (a (f i))
  let P:=fun i=>a (f i) • X (p (f i))
  let Q:=fun i=>a (f i) • X (q (f i))
  have cv : ∀ᶠ i in (D.l:Filter ℕ),v i∈sphere (0:E3) 1 := .of_forall (fun i=>by change dist (u (a (f i))) 0=1;rw [dist_zero_right,choice.1])
  have cp : ∀ᶠ i in (D.l:Filter ℕ),P i∈closedBall (0:E3) R := .of_forall (fun i=>mem_closedBall_zero_iff.mpr (pR (f i)))
  have cq : ∀ᶠ i in (D.l:Filter ℕ),Q i∈closedBall (0:E3) R := .of_forall (fun i=>mem_closedBall_zero_iff.mpr (qR (f i)))
  obtain ⟨m,_,mlim⟩:=(isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (D.l.map v) cv
  obtain ⟨x,_,xlim⟩:=(isCompact_closedBall (0:E3) R).ultrafilter_le_nhds' (D.l.map P) cp
  obtain ⟨y,_,ylim⟩:=(isCompact_closedBall (0:E3) R).ultrafilter_le_nhds' (D.l.map Q) cq
  have mc:Tendsto v (D.l:Filter ℕ) (𝓝 m) := mlim
  have xc:Tendsto P (D.l:Filter ℕ) (𝓝 x) := xlim
  have yc:Tendsto Q (D.l:Filter ℕ) (𝓝 y) := ylim
  have kb:Tendsto k atTop atTop := by
    apply tendsto_atTop_mono (f:=fun i:ℕ=>(i:ℝ)) (fun i=>by dsimp [k];linarith)
    exact tendsto_natCast_atTop_atTop
  have kf:Tendsto (fun i=>k (f i)) (D.l:Filter ℕ) atTop := (kb.comp inc.tendsto_atTop).mono_left D.finer
  have flat:=D.every_cluster_of_the_moving_sampled_unit_normals_of_an_unmarked_original_surface_gives_its_actual_central_plane normal choice mc
  have xs:=hot_material_limit_mem D (p ∘ f) xc (tendsto_atTop_mono (fun i=> ((lt_div_iff₀ (ap (f i))).2 (pHot (f i))).le) kf)
  have ys:=hot_material_limit_mem D (q ∘ f) yc (tendsto_atTop_mono (fun i=> ((lt_div_iff₀ (ap (f i))).2 (qHot (f i))).le) kf)
  have bound:=(cone D flat x xs y ys).2
  have lower:C*|inner ℝ (x-y) m|+ε≤dist x y :=
    le_of_tendsto_of_tendsto' ((tendsto_const_nhds.mul ((xc.sub yc).inner (𝕜:=ℝ) mc).abs).add_const ε) (xc.dist yc) (fun i=>(far (f i)).le)
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_pairs_of_sufficiently_curved_material_marks_in_a_bounded_rescaled_window_on_the_original_unmarked_surface_obey_one_uniform_spatial_cone_bound_up_to_any_prescribed_resolution
