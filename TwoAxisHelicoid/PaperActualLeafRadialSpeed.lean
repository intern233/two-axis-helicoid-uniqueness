import TwoAxisHelicoid.PaperActualLeafRadialMetric
import TwoAxisHelicoid.PaperRadialObservableDistance

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)

/-- The Riemannian norm of a tangent vector of the regular leaf in the
radial metric is its actual infinitesimal Euclidean speed divided by
the physical radius. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_radial_speed (atOrigin:(0:E3)∈S) :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    letI := A.intrinsicLeaf_isManifold regular
    let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
    ∃ g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x), ∀ q v,
      Real.sqrt (g.inner q v v)=‖mvfderiv 𝓘(ℝ,ℂ) X q v‖/‖X q‖ := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  obtain ⟨g,form⟩ := A.intrinsicLeaf_radial_metric regular atOrigin
  refine ⟨g,?_⟩
  intro q v
  have induced : (A.intrinsicLeafInducedMetric regular).inner q v v =
      ‖mvfderiv 𝓘(ℝ,ℂ) X q v‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    rfl
  rw [form,induced,Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)),Real.sqrt_inv,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),div_eq_inv_mul]

end TwoAxisHelicoid.Paper
