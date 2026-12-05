import TwoAxisHelicoid.PaperEveryOriginalSampleOnALeafThatAdheresToANonzeroSingularityJoinsItsTrueAxisComponentInAnyContainingOpenRegion
import TwoAxisHelicoid.PaperEveryFlatLevelWithASingleSingularityIsOneDensePuncturedLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Original points limiting to an arbitrary point of a positive planar
level join their true singular central axis inside the actual upper
halfspace, also when the original sequence limits directly to the axis. -/
theorem every_original_material_sample_on_one_positive_flat_level_joins_its_real_axial_fiber_in_the_same_true_upper_halfspace
    (s:PaperSurface){a:ℕ→ℝ}(sh:Tendsto a atTop (𝓝 0)){l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      K<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V→
      surfaceCurvatureScale (fun p=>a i • s.position p) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    {m x:E3}{c B:ℝ}(cp:0<c)(bc:B<c)(level:inner ℝ x m=c)
    (flat:IsFlatBlowdownPlane A m c)(sing:S=range (fun t:ℝ=>t • m)):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀(p b:ℕ→s.carrier),Tendsto (fun i=>X i (p i)) (l:Filter ℕ) (𝓝 x)→Tendsto (fun i=>X i (b i)) (l:Filter ℕ) (𝓝 (c • m))→
      ∀ᶠ i in (l:Filter ℕ),p i∈connectedComponentIn {q:s.carrier|B < inner ℝ (X i q) m} (b i):=by
  intro X p b pc ac
  let O:={y:E3|B < inner ℝ y m}
  have op:IsOpen O:=isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have mm:inner ℝ m m=1:=by rw [real_inner_self_eq_norm_sq,flat.1,one_pow]
  have atc:inner ℝ (c • m) m=c:=by rw [real_inner_smul_left,mm,mul_one]
  have zs:c • m∈S:=sing ▸ mem_range_self c
  have zo:c • m∈O:=by change B < inner ℝ (c • m) m;rwa [atc]
  have nz:c • m≠0:=smul_ne_zero cp.ne' (norm_ne_zero_iff.mp (flat.1.trans_ne one_ne_zero))
  by_cases eq:x=c • m
  · subst x
    exact arbitrary_two_original_samples_at_a_nonzero_singularity_share_the_actual_component_of_every_neighborhood s A.positive sh finer nz (blow _ zs) (op.mem_nhds zo) b p ac pc
  have unique:∀y∈S,inner ℝ y m=c→y=c • m:=by
    rintro y sy hy
    obtain ⟨t,rfl⟩:=sing ▸ sy
    rw [real_inner_smul_left,mm,mul_one] at hy
    rw [hy]
  obtain ⟨xr,which,_,cl⟩:=every_flat_level_with_one_singularity_is_one_dense_punctured_leaf finer A regular hits outside flat zs atc unique x level eq
  have sub:A.leaf x⊆O:=by intro v hv;rw [which] at hv;change B < inner ℝ v m;exact hv.1 ▸ bc
  exact original_samples_on_a_leaf_attach_inside_a_given_open_region_to_any_nonzero_singular_adherent_material_seed s sh finer A regular hits outside op xr sub cl zo nz (blow _ zs) p b pc ac
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_material_sample_on_one_positive_flat_level_joins_its_real_axial_fiber_in_the_same_true_upper_halfspace
