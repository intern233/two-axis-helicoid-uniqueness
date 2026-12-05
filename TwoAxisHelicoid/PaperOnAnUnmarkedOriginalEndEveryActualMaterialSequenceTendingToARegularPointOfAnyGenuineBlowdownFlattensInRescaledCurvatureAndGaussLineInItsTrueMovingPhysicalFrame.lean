import TwoAxisHelicoid.PaperEveryOriginalMaterialPointWithDefiniteRescaledCurvatureOrWithGaussLineTiltOnAnUnmarkedSurfaceLiesArbitrarilyCloseToAnActualMaterialPointOfArbitrarilyHighRescaledCurvatureAtEveryFarObservationScale

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- No planar-leaf assumption is required at a moving regular material limit. -/
theorem RawEndLimit.every_original_material_sequence_with_a_curvature_regular_spatial_limit_flattens_in_curvature_and_gauss_line_for_any_accurately_sampled_moving_plane
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a) {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3}(choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    {m x:E3}(mc:Tendsto (fun i=>u (a i)) (D.l:Filter ℕ) (𝓝 m))(p:ℕ→s.carrier)
    (xc:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) (D.l:Filter ℕ) (𝓝 x))
    (regular:x∉D.P){ε:ℝ}(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∀ᶠ i in (D.l:Filter ℕ),surfaceCurvatureScale s.position (p i)<ε*a i ∧
      (‖N (X (p i))-u (a i)‖<ε ∨ ‖N (X (p i))+u (a i)‖<ε) := by
  intro X
  have xl:x∈D.L:=by
    by_contra miss
    obtain ⟨V,nv,off⟩:=D.outside x miss
    have vin:∀ᶠ i in (D.l:Filter ℕ),a i • X (p i)∈V:=xc nv
    obtain ⟨i,pi,lost⟩:=(vin.and (D.finer off)).exists
    exact lost (p i) pi
  have central:=D.every_cluster_of_the_moving_sampled_unit_normals_of_an_unmarked_original_surface_gives_its_actual_central_plane normal choice mc
  have plane:=D.on_every_genuine_blowdown_of_an_unmarked_original_surface_every_height_attained_by_the_physical_support_carries_an_entire_affine_flat_plane central x xl
  obtain ⟨_,_,_,_,_,_,_,onlyOne⟩:=D.the_entire_curvature_singular_set_is_a_global_proper_bilipschitz_graph_over_exactly_all_true_flat_heights_including_the_core central
  obtain ⟨y,ys,yh⟩:=(onlyOne _ plane).exists
  have sep:x≠y:=fun eq=>regular (eq.symm ▸ ys)
  exact D.all_actual_material_approaching_a_different_spatial_point_at_the_height_of_a_true_singularity_flattens_in_curvature_and_in_its_moving_gauss_line normal choice mc p xc ys sep yh.symm ep

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.every_original_material_sequence_with_a_curvature_regular_spatial_limit_flattens_in_curvature_and_gauss_line_for_any_accurately_sampled_moving_plane
