import TwoAxisHelicoid.PaperNonzeroSingularPlanes
import TwoAxisHelicoid.PaperPhysicalFlatPlaqueUniformCone
import TwoAxisHelicoid.PaperRawUniformForbiddenGraphBalls
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A prescribed common affine-plane normal yields one uniform aperture
and a uniform radius relative to the distance to the origin. -/
theorem raw_short_singular_secants_of_prescribed_plane_normal
    (s:PaperSurface) (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) 
    {n:E3} (un:‖n‖=1)
    (planes:∀ o∈S, o≠0 → ∃ x∈L \ S, HasPuncturedMinimalDiskAt (A.leaf x) o ∧
      A.leaf x={z:E3 | inner ℝ n z=inner ℝ n o} \ S) :
    ∃ δ B:ℝ, 0<δ ∧ 0<B ∧
      ∀ o∈S, o≠0 → ∀ y∈S,dist y o<δ*‖o‖ → dist y o≤B*|inner ℝ n (y-o)| := by
  obtain ⟨c,α,cp,ap,graphs⟩ := raw_singular_graphs_with_uniform_forbidden_balls
    s a shrinks finer A blowup regular hits outside
  obtain ⟨J,jp,hor⟩ := physical_orthogonal_plaque_base_bound (A:=A)
  obtain ⟨K,kp,size⟩ := physical_orthogonal_plaque_spatial_bound (A:=A)
  refine ⟨c/(2*J),1+K/α,by positivity,by positivity,?_⟩
  intro o so nz y sy close
  obtain ⟨x,xr,disk,level⟩ := planes o so nz
  obtain ⟨r,Q,lo,_,void⟩ := graphs o so nz
  have rp : 0<r := (mul_pos cp (norm_pos_iff.mpr nz)).trans_le lo
  have equal := A.unique_leaf_of_punctured_minimal_disks so Q.leaf_regular xr (Q.removable_disk rp) disk
  have flat (z:E3) (hz:z∈A.leaf Q.leafPoint) : inner ℝ n z=inner ℝ n o := by
    rw [equal,level] at hz
    exact hz.1
  apply Q.singular_cone_in_the_common_normal rp un (Q.flat_leaf_means_constant_physical_height flat)
    ap jp kp (hor _ _ Q) (size _ _ Q) void y sy
  have hj : 0<2*J := by positivity
  calc
    2*J*dist y o < (2*J)*(c/(2*J)*‖o‖) := mul_lt_mul_of_pos_left close hj
    _ = c*‖o‖ := by field_simp
    _ ≤ r := lo

/-- A single unit normal and two constants work simultaneously at every
nonzero raw singularity, on a radius proportional to its distance to the
origin. The direction is the true normal of every canonical singular
plaque; every sufficiently short singular secant obeys the cone bound. -/
theorem raw_singular_set_has_one_scale_invariant_physical_height
    {s:PaperSurface} {N:s.carrier→E3}
    (hN_cont:Continuous N) (hN_unit:∀ p,‖N p‖=1)
    (hN_perp:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫=0)
 (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) :
  (∃ o∈S, o≠0) → ∃ (n:E3) (δ B:ℝ), ‖n‖=1 ∧ 0<δ ∧ 0<B ∧
    (∀ o∈S, o≠0 → ∃ x∈L \ S, HasPuncturedMinimalDiskAt (A.leaf x) o ∧
      A.leaf x={z:E3 | inner ℝ n z=inner ℝ n o} \ S) ∧
    ∀ o∈S, o≠0 → ∀ y∈S,dist y o<δ*‖o‖ → dist y o≤B*|inner ℝ n (y-o)| := by
  intro has
  obtain ⟨n,un,planes⟩ := raw_nonzero_singularities_share_complete_parallel_physical_planes
    hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside has
  have models (o:E3) (so:o∈S) (nz:o≠0) :
      ∃ x∈L \ S, HasPuncturedMinimalDiskAt (A.leaf x) o ∧ A.leaf x={z:E3 | inner ℝ n z=inner ℝ n o} \ S := by
    obtain ⟨x,xr,disk,_,level,_⟩ := planes o so nz
    exact ⟨x,xr,disk,level⟩
  obtain ⟨δ,B,dp,bp,cone⟩ := raw_short_singular_secants_of_prescribed_plane_normal s a shrinks finer A
    blowup regular hits outside un models
  exact ⟨n,δ,B,un,dp,bp,models,cone⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_singular_set_has_one_scale_invariant_physical_height
