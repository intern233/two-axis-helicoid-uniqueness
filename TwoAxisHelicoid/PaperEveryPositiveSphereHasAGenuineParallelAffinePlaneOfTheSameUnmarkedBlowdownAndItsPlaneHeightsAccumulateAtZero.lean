import TwoAxisHelicoid.PaperEveryPositiveSphereOfAnArbitraryOriginalBlowdownContainsAnActualCurvatureSingularityOrATrueDoubleSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A single normal per blowdown works at all physical radii. On each
sphere a genuine singular or double material contact lies in a full
parallel affine plane at distance at most that radius from the origin. -/
theorem one_normal_per_unmarked_blowdown_gives_a_genuine_flat_level_through_a_singular_or_double_contact_on_every_positive_sphere
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    : ∃m:E3,‖m‖=1 ∧ ∀ρ:ℝ,0<ρ→∃x:E3,‖x‖=ρ ∧
      (x∈S ∨ HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l S L x) ∧
      IsFlatBlowdownPlane A m (inner ℝ x m) ∧ |inner ℝ x m|≤ρ:=by
  obtain ⟨m,d,_,seed,_,_,_⟩:=every_actual_blowdown_of_every_unmarked_original_embedded_minimal_punctured_torus_contains_a_genuine_affine_plane s finer sh A blow regular hits outside
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  refine ⟨m,seed.1,?_⟩
  intro ρ rp
  obtain ⟨x,xr,contact⟩:=every_positive_sphere_in_every_actual_blowdown_of_an_arbitrary_original_surface_has_a_singular_or_genuine_double_point
    s normal finer sh A regular hits outside ρ rp
  have bound:|inner ℝ x m|≤ρ:=by simpa only [xr,seed.1,mul_one] using abs_real_inner_le_norm x m
  refine ⟨x,xr,contact,?_,bound⟩
  rcases contact with sing|dbl
  · have ne:x≠0:=norm_pos_iff.mp (rp.trans_eq xr.symm)
    exact a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s finer sh A blow regular hits outside A.closedL seed x sing ne
  · exact a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet s finer sh A blow regular hits outside nc nu orth seed dbl

/-- Arbitrarily close full affine planes exist inside the specified
atlas, for every raw unmarked torus without further end hypotheses. -/
theorem arbitrarily_near_the_origin_of_every_actual_unmarked_blowdown_are_genuine_affine_flat_planes_of_that_same_atlas
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    : ∀ε:ℝ,0<ε→∃(n:E3)(c:ℝ),IsFlatBlowdownPlane A n c ∧ |inner ℝ (0:E3) n-c|<ε:=by
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨m,_,all⟩:=one_normal_per_unmarked_blowdown_gives_a_genuine_flat_level_through_a_singular_or_double_contact_on_every_positive_sphere
    s normal finer sh A blow regular hits outside
  intro ε ep
  obtain ⟨x,_,_,plane,bound⟩:=all (ε/2) (half_pos ep)
  exact ⟨m,inner ℝ x m,plane,by simpa only [inner_zero_left,zero_sub,abs_neg] using bound.trans_lt (half_lt_self ep)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_normal_per_unmarked_blowdown_gives_a_genuine_flat_level_through_a_singular_or_double_contact_on_every_positive_sphere
#print axioms TwoAxisHelicoid.Paper.arbitrarily_near_the_origin_of_every_actual_unmarked_blowdown_are_genuine_affine_flat_planes_of_that_same_atlas

