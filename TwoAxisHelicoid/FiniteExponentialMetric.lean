import TwoAxisHelicoid.HadamardMetricCoefficients
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Exponential.CompactBall

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Metric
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

omit [SigmaCompactSpace M] in
/-- Positive pullback coefficients wherever the actual exponential is
defined on a nonpositively curved manifold. Completeness is unnecessary. -/
theorem finite_exponential_metric_positive
    (g : SmoothRiemannianMetric I M) (p : M)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace I x),
      g.inner x (riemannOp (LeviCivita (I := I) g) x v Y Y) v≤0)
    {z : E} (domain : normalFrame (I := I) g p z∈expDomain (I := I) g p)
    {v : E} (nonzero : v≠0) : 0<hadamardMetricCoefficients g p z v v := by
  apply pullbackMetricCoefficients_pos g ?_ nonzero
  rw [mfderiv_framedExpMap g p domain]
  exact (injective_mfderiv_expMap_of_curvature_upper_bound g p
    (normalFrame (I := I) g p z) domain (κ := 0) (by positivity)
    (fun t _ v => by rw [zero_mul]; exact nonpositive _ v _)).comp
      (normalFrame (I := I) g p).injective

omit [SigmaCompactSpace M] in
/-- All actual normal-coordinate metric properties on a finite domain;
no global exponential diffeomorphism or completeness is assumed. -/
theorem finite_exponential_metric_data
    (g : SmoothRiemannianMetric I M) (p : M) {Ω : Set E} (openΩ : IsOpen Ω)
    (domain : ∀ z∈Ω,normalFrame (I := I) g p z∈expDomain (I := I) g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace I x),
      g.inner x (riemannOp (LeviCivita (I := I) g) x v Y Y) v≤0) :
    ContDiffOn ℝ ∞ (hadamardMetricCoefficients g p) Ω ∧
      (∀ z∈Ω,∀ u v,hadamardMetricCoefficients g p z u v=hadamardMetricCoefficients g p z v u) ∧
      (∀ z∈Ω,∀ v,v≠0 → 0<hadamardMetricCoefficients g p z v v) ∧
      (∀ z∈Ω,∀ v,hadamardMetricCoefficients g p z z v=inner ℝ z v) ∧
      IsLocalDiffeomorphOn 𝓘(ℝ,E) I ∞ (framedExpMap (I := I) g p) Ω := by
  refine ⟨?_,fun z _ u v => hadamard_metric_symmetric g p z u v,
    fun z hz v hv => finite_exponential_metric_positive g p nonpositive (domain z hz) hv,
    fun z hz v => gauss_lemma_framedExpMap g p v (domain z hz),?_⟩
  · apply contDiffOn_pullback_metric_coefficients g openΩ
    exact fun z hz => (contMDiffAt_framedExpMap g p (domain z hz)).contMDiffWithinAt
  · refine isLocalDiffeomorphOn_framedExpMap g p openΩ domain ?_
    intro z hz
    rw [mfderiv_framedExpMap g p (domain z hz)]
    exact (injective_mfderiv_expMap_of_curvature_upper_bound g p
      (normalFrame (I := I) g p z) (domain z hz) (κ := 0) (by positivity)
      (fun t _ v => by rw [zero_mul]; exact nonpositive _ v _)).comp
        (normalFrame (I := I) g p).injective

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [T2Space (TangentBundle I M)] in
/-- Compactness of one actual intrinsic closed ball supplies the whole
finite exponential domain. This is a local substitute for completeness. -/
theorem framed_exp_domain_of_compact_ball
    (g : SmoothRiemannianMetric I M) (metricNorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {R : ℝ}
    (compact : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (closedEBall p (ENNReal.ofReal R)))
    {z : E} (inside : z∈ball (0:E) R) :
    normalFrame (I := I) g p z∈expDomain (I := I) g p := by
  apply mem_expDomain_of_isCompact_closedEBall g metricNorm p _ ?_ compact
  rw [normalFrame_inner,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg z)]
  simpa only [mem_ball,dist_zero_right] using inside

/-- A compact intrinsic ball in a nonpositively curved surface gives all
finite normal-coordinate coefficient hypotheses used by the local estimates. -/
theorem compact_ball_exponential_metric_data
    (g : SmoothRiemannianMetric I M) (metricNorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {R : ℝ}
    (compact : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (closedEBall p (ENNReal.ofReal R)))
    (nonpositive : ∀ (x : M) (v Y : TangentSpace I x),
      g.inner x (riemannOp (LeviCivita (I := I) g) x v Y Y) v≤0) :
    ContDiffOn ℝ ∞ (hadamardMetricCoefficients g p) (ball (0:E) R) ∧
      (∀ z∈ball (0:E) R,∀ u v,
        hadamardMetricCoefficients g p z u v=hadamardMetricCoefficients g p z v u) ∧
      (∀ z∈ball (0:E) R,∀ v,v≠0 → 0<hadamardMetricCoefficients g p z v v) ∧
      (∀ z∈ball (0:E) R,∀ v,hadamardMetricCoefficients g p z z v=inner ℝ z v) ∧
      IsLocalDiffeomorphOn 𝓘(ℝ,E) I ∞ (framedExpMap (I := I) g p) (ball (0:E) R) :=
  finite_exponential_metric_data g p isOpen_ball
    (fun _ hz => framed_exp_domain_of_compact_ball g metricNorm p compact hz) nonpositive

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_ball_exponential_metric_data
