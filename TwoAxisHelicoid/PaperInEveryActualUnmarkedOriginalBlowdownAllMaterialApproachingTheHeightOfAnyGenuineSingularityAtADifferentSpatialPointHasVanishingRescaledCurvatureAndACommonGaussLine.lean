import TwoAxisHelicoid.PaperForEveryTrueEndBlowdownOfAnyUnmarkedOriginalSurfaceItsEntireCurvatureSingularSetIsAGlobalProperBilipschitzGraphOverExactlyAllFlatHeightsIncludingItsCollapsedCentralFiber
import TwoAxisHelicoid.PaperAtEveryNonzeroSpatialEquatorialClusterOfEveryUnmarkedOriginalEndLimitAllActualRescaledMaterialCurvaturesVanishAndEveryPhysicalNormalLineTendsToTheMovingTrueEquatorialNormal

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- A true curvature column point controls every original sheet on its own
plane outside that point, including when the plane does not pass through
the collapsed topology. -/
theorem RawEndLimit.all_actual_material_approaching_a_different_spatial_point_at_the_height_of_a_true_singularity_flattens_in_curvature_and_in_its_moving_gauss_line
    {s:PaperSurface} {a:ℕ→ℝ} (D:RawEndLimit s a) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3} (choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    {m x y:E3} (mc:Tendsto (fun i=>u (a i)) (D.l:Filter ℕ) (𝓝 m))
    (q:ℕ→s.carrier) (xc:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (D.l:Filter ℕ) (𝓝 x))
    (ys:y∈D.P) (sep:x≠y) (equal:inner ℝ x m=inner ℝ y m) {ε:ℝ} (ep:0<ε) :
    let X:=coordinateToEuclidean ∘ s.position
    ∀ᶠ i in (D.l:Filter ℕ),surfaceCurvatureScale s.position (q i)<ε*a i ∧
      (‖N (X (q i))-u (a i)‖<ε ∨ ‖N (X (q i))+u (a i)‖<ε) := by
  intro X
  have central:=D.every_cluster_of_the_moving_sampled_unit_normals_of_an_unmarked_original_surface_gives_its_actual_central_plane normal choice mc
  obtain ⟨_,_,_,_,_,image,_,onlyOne⟩:=D.the_entire_curvature_singular_set_is_a_global_proper_bilipschitz_graph_over_exactly_all_true_flat_heights_including_the_core central
  have flat:IsFlatBlowdownPlane D.atlas m (inner ℝ y m) := by
    change inner ℝ y m∈{c:ℝ | IsFlatBlowdownPlane D.atlas m c}
    rw [←image];exact ⟨y,ys,rfl⟩
  have reg:x∈D.L \ D.P := ⟨flat.2.1 equal,fun xs=>sep ((onlyOne _ flat).unique ⟨xs,equal⟩ ⟨ys,rfl⟩)⟩
  have tangent:=flat.2.2.2 x reg equal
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
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.all_actual_material_approaching_a_different_spatial_point_at_the_height_of_a_true_singularity_flattens_in_curvature_and_in_its_moving_gauss_line
