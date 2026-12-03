import TwoAxisHelicoid.PaperActualLeafInducedMetric
import TwoAxisHelicoid.PaperActualLeafIntrinsicConnected
import TwoAxisHelicoid.PaperConnectedLeafSigmaCompact
import TwoAxisHelicoid.IntrinsicSurfaceMetric
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Conformal.OfContDiff

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)

/-- Countability follows from the metric induced by the actual
immersion and intrinsic connectedness. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_countability :
    letI := A.intrinsicLeafTopology regular
    SigmaCompactSpace (IntrinsicBlowdownLeaf A x) ∧ SecondCountableTopology (IntrinsicBlowdownLeaf A x) := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  let _ := A.intrinsicLeaf_pathConnected regular
  let _ := intrinsicSurfaceMetric (A.intrinsicLeafInducedMetric regular)
  let _ := ChartedSpace.locallyCompactSpace ℂ (IntrinsicBlowdownLeaf A x)
  let sc:=sigmaCompact_of_connected_locallyCompact_paracompact (IntrinsicBlowdownLeaf A x)
  exact ⟨sc,ChartedSpace.secondCountable_of_sigmaCompact ℂ _⟩

/-- The radially rescaled leaf metric exists on every regular leaf when
the origin belongs to the singular set. Its coefficient is exactly the
inverse square physical radius. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_radial_metric (atOrigin:(0:E3)∈S) :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    letI := A.intrinsicLeaf_isManifold regular
    ∃ g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x),∀ q v w,
      g.inner q v w=(‖q.position‖^2)⁻¹*(A.intrinsicLeafInducedMetric regular).inner q v w := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  have away (q:IntrinsicBlowdownLeaf A x) : X q≠0 := fun hz=>
    (A.leaf_subset_regular regular q.mem_leaf).2 (by change X q∈S;rw [hz];exact atOrigin)
  let F:=fun q:IntrinsicBlowdownLeaf A x=>-Real.log ‖X q‖
  have sf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ F := by
    have sx := (A.intrinsicLeaf_position_immersion regular).1
    intro q
    have germ : ContDiffAt ℝ ∞ (fun y:E3=> -Real.log ‖y‖) (X q) :=
      ((contDiffAt_id.norm ℝ (away q)).log (norm_ne_zero_iff.mpr (away q))).neg
    exact germ.contMDiffAt.comp q (sx q)
  refine ⟨conformalMetricOfContDiff (A.intrinsicLeafInducedMetric regular) F sf,?_⟩
  intro q v w
  rw [conformalMetricOfContDiff_inner]
  change Real.exp (2*(-Real.log ‖X q‖))*_=(‖X q‖^2)⁻¹*_
  rw [two_mul,Real.exp_add,Real.exp_neg,Real.exp_log (norm_pos_iff.mpr (away q)),sq,mul_inv]

end TwoAxisHelicoid.Paper
