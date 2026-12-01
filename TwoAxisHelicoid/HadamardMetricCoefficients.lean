import TwoAxisHelicoid.PlateauOperatorInstances
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Pullback.Coefficients
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Exponential.Hadamard

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]


/-- The coefficient field of the actual complete exponential map. -/
def hadamardMetricCoefficients (g : SmoothRiemannianMetric I M) (p : M) :
    E → E →L[ℝ] E →L[ℝ] ℝ :=
  pullbackMetricCoefficients g (framedExpMap (I := I) g p)

theorem hadamard_metric_smooth (g : SmoothRiemannianMetric I M)
    (metricNorm : IsMetricNorm (I := I) (M := M) g) (p : M) :
    ContDiff ℝ ∞ (hadamardMetricCoefficients g p) := by
  apply contDiffOn_univ.mp
  apply contDiffOn_pullback_metric_coefficients g isOpen_univ
  intro z _
  apply (contMDiffAt_framedExpMap g p ?_).contMDiffWithinAt
  rw [expDomain_eq_univ_of_completeSpace g metricNorm p]
  exact mem_univ _

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem hadamard_metric_symmetric (g : SmoothRiemannianMetric I M)
    (p : M) (z u v : E) :
    hadamardMetricCoefficients g p z u v=hadamardMetricCoefficients g p z v u :=
  g.symm _ _ _

theorem hadamard_metric_positive (g : SmoothRiemannianMetric I M)
    (metricNorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace I x),
      g.inner x (riemannOp (LeviCivita (I := I) g) x v Y Y) v ≤ 0)
    (z v : E) (nonzero : v≠0) :
    0<hadamardMetricCoefficients g p z v v := by
  have domain : normalFrame (I := I) g p z∈expDomain (I := I) g p := by
    rw [expDomain_eq_univ_of_completeSpace g metricNorm p]
    exact mem_univ _
  apply pullbackMetricCoefficients_pos g ?_ nonzero
  rw [mfderiv_framedExpMap g p domain]
  exact (injective_mfderiv_expMap_of_curvature_upper_bound g p
    (normalFrame (I := I) g p z) domain (κ := 0) (by positivity)
    (fun t _ v => by rw [zero_mul]; exact nonpositive _ v _)).comp
      (normalFrame (I := I) g p).injective

theorem hadamard_metric_gauss (g : SmoothRiemannianMetric I M)
    (metricNorm : IsMetricNorm (I := I) (M := M) g) (p : M) (z v : E) :
    hadamardMetricCoefficients g p z z v=inner ℝ z v := by
  apply gauss_lemma_framedExpMap g p v
  rw [expDomain_eq_univ_of_completeSpace g metricNorm p]
  exact mem_univ _

omit [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem hadamard_metric_at_origin (g : SmoothRiemannianMetric I M)
    (p : M) (u v : E) :
    hadamardMetricCoefficients g p 0 u v=inner ℝ u v := by
  have domain : normalFrame (I := I) g p 0∈expDomain (I := I) g p := by
    rw [map_zero]
    exact zero_mem_expDomain g p
  have derivative : (mfderiv 𝓘(ℝ,E) I (framedExpMap (I := I) g p) 0 : E →L[ℝ] E)=
      (normalFrame (I := I) g p).toContinuousLinearMap := by
    rw [mfderiv_framedExpMap g p domain,map_zero]
    change (mfderiv 𝓘(ℝ,E) I (fun w : E => expMap (I := I) g p (show TangentSpace I p from w)) (0:E)).comp
      (normalFrame (I := I) g p).toContinuousLinearMap=_
    rw [mfderiv_expMap_at_zero]
    rfl
  have origin : framedExpMap (I := I) g p 0=p := by
    rw [framedExpMap_apply,map_zero,expMap_zero]
  change (g.inner (framedExpMap (I := I) g p 0) : E →L[ℝ] E →L[ℝ] ℝ)
    ((mfderiv 𝓘(ℝ,E) I (framedExpMap (I := I) g p) 0 : E →L[ℝ] E) u)
    ((mfderiv 𝓘(ℝ,E) I (framedExpMap (I := I) g p) 0 : E →L[ℝ] E) v)=_
  rw [derivative,origin]
  exact normalFrame_inner g p u v

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.hadamard_metric_at_origin
#print axioms TwoAxisHelicoid.hadamard_metric_positive
