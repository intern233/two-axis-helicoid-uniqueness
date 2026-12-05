import TwoAxisHelicoid.PaperEveryGenuineNonzeroCurvatureSingularityHasAWholeMacroscopicEquatorialWedgeOfUniformOriginalCurvatureWithoutAnAssumedFlatLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold

/-- This cone condition applies to the complete true blowdown singular
set. There is no hypothesis on its regular leaves, planar levels or
axis lines, nor a choice of relative curvature rates at two points. -/
theorem the_entire_nonzero_singular_set_of_every_genuine_original_blowdown_has_a_pointwise_double_cone_with_universal_aperture :
    ∃γ>0,∀(s:PaperSurface){a:ℕ→ℝ},(∀i,0<a i) → Tendsto a atTop (𝓝 0) →
    ∀S:Set E3,
    (∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ K<surfaceCurvatureScale (fun q=>a i • s.position q) p) →
    ∀z∈S,z≠0 → ∃(m:E3)(R:ℝ),‖m‖=1 ∧ 0<R ∧
      ∀w∈S,dist w z<R → w=z ∨ γ*dist w z< |inner ℝ (w-z) m| :=by
  obtain ⟨γ,gp,all⟩:=every_nonzero_raw_singularity_has_a_macroscopic_equatorial_wedge_of_controlled_original_curvature_without_any_flat_leaf_hypothesis
  refine ⟨γ,gp,?_⟩
  intro s a ap shr S sing z zs nz
  obtain ⟨m,ι,R,mu,it,rp,reg⟩:=all s ap shr z nz (sing z zs)
  refine ⟨m,R,mu,rp,?_⟩
  intro w ws close
  by_cases eq:w=z
  · exact Or.inl eq
  right
  by_contra! horiz
  have dp:=dist_pos.mpr eq
  have eps:0<γ*dist w z/8:=by positivity
  have samples:=it.eventually (sing w ws (ball w (γ*dist w z/8)) (ball_mem_nhds w eps) (1/(γ*dist w z)))
  obtain ⟨j,⟨p,near,big⟩,small⟩:=(samples.and (reg w eq close horiz)).exists
  exact big.not_ge (small p (mem_ball.mp near))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_entire_nonzero_singular_set_of_every_genuine_original_blowdown_has_a_pointwise_double_cone_with_universal_aperture
