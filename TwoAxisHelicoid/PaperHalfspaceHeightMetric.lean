import TwoAxisHelicoid.PaperActualLeafRadialMetric
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Completeness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Metric

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The complete radial metric bounds below the height-rescaled metric of a
surface lying in an open halfspace through the origin. The new metric has
the full bilinear coefficient `1 / (T X)^2` at each physical point. -/
theorem complete_height_metric_of_complete_radial_metric
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g radial : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (complete : RiemannianMetricComplete radial)
    (X : M→E3) (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X)
    (coefficient : ∀ q v w, radial.inner q v w = (‖X q‖^2)⁻¹*g.inner q v w)
    (T : E3→L[ℝ]ℝ) (unit : ‖T‖≤1) (positive : ∀ q, 0<T (X q)) :
    ∃ height : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M, RiemannianMetricComplete height ∧
      ∀ q v w, height.inner q v w = ((T (X q))^2)⁻¹*g.inner q v w := by
  let F := fun q => -Real.log (T (X q))
  have sf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ F := by
    intro q
    have germ : ContDiffAt ℝ ∞ (fun y:E3 => -Real.log (T y)) (X q) :=
      (T.contDiff.contDiffAt.log (positive q).ne').neg
    exact germ.contMDiffAt.comp q (smooth q)
  let height := conformalMetricOfContDiff g F sf
  have form (q:M) (v w : TangentSpace 𝓘(ℝ,ℂ) q) :
      height.inner q v w = ((T (X q))^2)⁻¹*g.inner q v w := by
    rw [conformalMetricOfContDiff_inner]
    change Real.exp (2*(-Real.log (T (X q))))*_=_
    rw [two_mul,Real.exp_add,Real.exp_neg,Real.exp_log (positive q),sq,mul_inv]
  refine ⟨height, RiemannianMetricComplete.of_lower complete (c:=1) zero_lt_one ?_, form⟩
  intro q v
  rw [one_mul,form,coefficient]
  have le : T (X q)≤‖X q‖ := calc
    T (X q) = ‖T (X q)‖ := (Real.norm_of_nonneg (positive q).le).symm
    _ ≤ ‖T‖*‖X q‖ := T.le_opNorm _
    _ ≤ 1*‖X q‖ := mul_le_mul_of_nonneg_right unit (norm_nonneg _)
    _ = ‖X q‖ := one_mul _
  apply mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos (positive q)) (pow_le_pow_left₀ (positive q).le le 2))
  by_cases hv : v=0
  · simp [hv]
  · exact (g.pos q v hv).le

/-- The comparison on the actual blowdown leaf, with its physical
position and ordinary induced Riemannian metric. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_height_metric {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)
    (T:E3→L[ℝ]ℝ) (unit:‖T‖≤1) :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    letI := A.intrinsicLeaf_isManifold regular
    letI := A.intrinsicLeaf_hausdorff regular
    letI := (A.intrinsicLeaf_countability regular).1
    ∀ g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x), RiemannianMetricComplete g →
      (∀ q v w,g.inner q v w=(‖q.position‖^2)⁻¹*(A.intrinsicLeafInducedMetric regular).inner q v w) →
      (∀ q:IntrinsicBlowdownLeaf A x,0<T q.position) →
      ∃ k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x), RiemannianMetricComplete k ∧
        ∀ q v w,k.inner q v w=((T q.position)^2)⁻¹*(A.intrinsicLeafInducedMetric regular).inner q v w := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  let _ := (A.intrinsicLeaf_countability regular).1
  intro g complete form positive
  exact complete_height_metric_of_complete_radial_metric (A.intrinsicLeafInducedMetric regular) g complete
    (IntrinsicBlowdownLeaf.position (A:=A) (x:=x)) (A.intrinsicLeaf_position_immersion regular).1 form T unit positive

end TwoAxisHelicoid.Paper
