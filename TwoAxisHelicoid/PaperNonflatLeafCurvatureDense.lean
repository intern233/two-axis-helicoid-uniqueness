import TwoAxisHelicoid.PaperLeafPlanarCurvatureGerm
import TwoAxisHelicoid.PaperNonflatHalfstableLeafAccumulation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology InnerProductSpace Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Positive physical curvature occurs arbitrarily close to each point of any genuinely nonplanar regular leaf. No sheet multiplicity or intrinsic stability occurs as a premise. -/
theorem BlowdownRegularAtlas.nonflat_regular_leaf_curved_in_every_neighborhood
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (nf:¬∃ n:E3,‖n‖=1 ∧ ∀ y∈A.leaf x,∀ v∈A.tangentPlane y,⟪coordinateToEuclidean v,n⟫_ℝ=0) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    ∀ p:IntrinsicBlowdownLeaf A x,∃ᶠ q in 𝓝 p,0<surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x:=x)) q := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  intro p
  by_contra h
  have zero:∀ᶠ q in 𝓝 p,surfaceCurvatureScale Y q=0:=
    (not_frequently.mp h).mono fun q hq=>le_antisymm (le_of_not_gt hq) (surfaceCurvatureScale_nonnegative Y q)
  obtain ⟨n,b,unit,plane⟩:=A.flat_curvature_germ_yields_global_affine_plane reg p zero
  exact nf (A.common_tangent_normal_of_affine_leaf reg n unit plane)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.nonflat_regular_leaf_curved_in_every_neighborhood
