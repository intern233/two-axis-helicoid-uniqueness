import TwoAxisHelicoid.PaperEveryGenuineUnmarkedOriginalEndLimitHasExactlyOneCurvatureSingularityOnItsTrueCentralPlaneAndThatSingularityIsTheCollapsedTopologyCarryingOrigin
import TwoAxisHelicoid.PaperOnAnUnmarkedOriginalSurfaceEveryChoiceOfPhysicallySampledCentralPlaneNormalsVariesArbitrarilyLittleAcrossEveryUniformlyBoundedRatioOfSufficientlyLargeSpatialScales
import TwoAxisHelicoid.PaperAllMaterialCurvatureVanishesOnOneFlatLeaf
import TwoAxisHelicoid.PaperParallelRegularBlowdownPlaquesControlAllMaterialNormalLinesOnEveryCompactSubsetOfTheirRegion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- All actual material sheets near a nonzero point of the true central plane
flatten, including along any converging family of sampled central normals. -/
theorem RawEndLimit.all_material_with_a_nonzero_equatorial_spatial_limit_has_vanishing_rescaled_curvature_and_its_gauss_lines_follow_the_moving_sampled_central_normal
    {s:PaperSurface} {a:ℕ→ℝ} (D:RawEndLimit s a) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3} (choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    {m x:E3} (mc:Tendsto (fun i=>u (a i)) (D.l:Filter ℕ) (𝓝 m))
    (q:ℕ→s.carrier) (xc:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (D.l:Filter ℕ) (𝓝 x))
    (nz:x≠0) (zero:inner ℝ x m=0) {ε:ℝ} (ep:0<ε) :
    let X:=coordinateToEuclidean ∘ s.position
    ∀ᶠ i in (D.l:Filter ℕ),surfaceCurvatureScale s.position (q i)<ε*a i ∧
      (‖N (X (q i))-u (a i)‖<ε ∨ ‖N (X (q i))+u (a i)‖<ε) := by
  intro X
  have flat:=D.every_cluster_of_the_moving_sampled_unit_normals_of_an_unmarked_original_surface_gives_its_actual_central_plane normal choice mc
  have reg:x∈D.L \ D.P := ⟨flat.2.1 zero,fun xs=>nz ((D.the_actual_curvature_singular_set_meets_its_true_central_plane_exactly_at_the_collapsed_topological_core flat x xs).1 zero)⟩
  have tangent:=flat.2.2.2 x reg zero
  obtain ⟨r,rp,cv⟩:=all_actual_sheets_near_one_flat_leaf_have_vanishing_rescaled_curvature D.atlas D.finer D.regular D.outside reg flat.1 tangent ep
  have decay := cv.and (Metric.tendsto_nhds.mp xc r rp)
  have sign:=D.atlas.given_normal_eq_chart_sign reg flat.1 (tangent x (D.atlas.mem_leaf_self x))
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨σ,sg,nlim⟩:=regular_seq_unit_normal_tendsto unit orth D.atlas D.finer D.regular D.hits D.outside reg xc
  let m₀:=euclideanUnitChartNormal (D.atlas.patches x reg).position 0
  change m=m₀ ∨ m= -m₀ at sign
  change Tendsto (fun i=>N (X (q i))) (D.l:Filter ℕ) (𝓝 (σ • m₀)) at nlim
  have orient:σ • m₀=m ∨ σ • m₀= -m:=by
    rcases sg with h|h <;> rcases sign with e|e <;> simp [h,e]
  rcases orient with hm|hm
  · rw [hm] at nlim
    have norms : Tendsto (fun i=>‖N (X (q i))-u (a i)‖) (D.l:Filter ℕ) (𝓝 0) := by
      simpa only [sub_self,norm_zero] using (nlim.sub mc).norm
    filter_upwards [decay,norms.eventually_lt_const ep] with i hi ni
    exact ⟨hi.1 _ hi.2,Or.inl ni⟩
  · rw [hm] at nlim
    have norms : Tendsto (fun i=>‖N (X (q i))+u (a i)‖) (D.l:Filter ℕ) (𝓝 0) := by
      simpa only [neg_add_cancel,norm_zero] using (nlim.add mc).norm
    filter_upwards [decay,norms.eventually_lt_const ep] with i hi ni
    exact ⟨hi.1 _ hi.2,Or.inr ni⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.all_material_with_a_nonzero_equatorial_spatial_limit_has_vanishing_rescaled_curvature_and_its_gauss_lines_follow_the_moving_sampled_central_normal
