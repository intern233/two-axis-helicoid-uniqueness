import TwoAxisHelicoid.PaperRadialCompactIntrinsicBalls

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A stable regular leaf in a genuine blowdown with isolated singular
origin obeys the scale-invariant curvature bound at every point. The
ordinary metric can be incomplete at the puncture. -/
theorem BlowdownRegularAtlas.isolated_stable_leaf_quadratic_curvature
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    (atOrigin:(0:E3)∈S) (isolated:S⊆{0})
    (bounded:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    let g:=A.intrinsicLeafInducedMetric reg
    (∀ f:IntrinsicBlowdownLeaf A x→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun p=> -2*surfaceGaussianCurvature g p) f) →
    ∀ q:IntrinsicBlowdownLeaf A x,‖q.position‖*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x:=x)) q≤
      8*universalStableCurvatureConstant := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  let g:=A.intrinsicLeafInducedMetric reg
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  dsimp only
  intro stable q
  have nz:X q≠0:=fun eq=>(A.leaf_subset_regular reg q.mem_leaf).2 (show q.position∈S from (show q.position=0 from eq).symm ▸ atOrigin)
  obtain ⟨k,form,full⟩:=A.isolated_intrinsicLeaf_radial_complete finer reg atOrigin isolated bounded hits outside
  have cp:=induced_closed_quarter_ball_compact_of_radial g k X (A.intrinsicLeaf_position_nonexpanding reg)
    form full q nz
  have radius:2*(‖X q‖/8)=‖X q‖/4:=by ring
  obtain ⟨sm,iso,regs,zero⟩:=A.intrinsicLeaf_minimal_data reg
  have bound:=stable_immersed_universal_curvature_estimate g sm iso regs zero (A.intrinsicLeaf_sectional_nonpositive reg)
    stable q (‖X q‖/8) (by positivity) (by rw [radius];exact cp)
  have rew:‖X q‖*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x:=x)) q=
      8*((‖X q‖/8)*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x:=x)) q):=by ring
  change ‖X q‖*surfaceCurvatureScale _ q≤_
  rw [rew]
  exact mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ)≤8)

end TwoAxisHelicoid.Paper
