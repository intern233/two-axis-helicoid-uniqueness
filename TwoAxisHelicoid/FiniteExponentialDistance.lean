import TwoAxisHelicoid.FiniteExponentialMetric
import TwoAxisHelicoid.RadialDiskNormalVariation
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.CurveSpeedCalculus
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Distance.Basic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- Finite radial exponential curves have their exact actual speed. -/
theorem finite_exponential_radial_speed
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {z : ℂ} {t : ℝ}
    (domain : normalFrame g p (t • z)∈expDomain g p) :
    riemannianCurveSpeed g (fun s : ℝ => framedExpMap g p (s • z)) t=‖z‖ := by
  have radial : hadamardMetricCoefficients g p (t • z) z z=‖z‖^2 := by
    by_cases zero : t=0
    · rw [zero,zero_smul,hadamard_metric_at_origin,real_inner_self_eq_norm_sq]
    · have gauss := gauss_lemma_framedExpMap g p z domain
      change hadamardMetricCoefficients g p (t • z) (t • z) z=inner ℝ (t • z) z at gauss
      simp only [map_smul,_root_.smul_apply,smul_eq_mul,real_inner_smul_left,
        real_inner_self_eq_norm_sq] at gauss
      exact mul_left_cancel₀ zero gauss
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight z
  have chain := mfderiv_comp (f := (L : ℝ → ℂ)) (g := framedExpMap g p) t
    ((contMDiffAt_framedExpMap g p domain).mdifferentiableAt (by simp))
    ((L.contMDiff (n := (∞:ℕ∞ω))).mdifferentiableAt (by simp))
  rw [L.mfderiv_eq] at chain
  have derivative : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ)
      (fun s : ℝ => framedExpMap g p (s • z)) t : ℝ →L[ℝ] ℂ)=
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) (t • z) : ℂ →L[ℝ] ℂ).comp L := chain
  have applied := congrArg (fun D : ℝ →L[ℝ] ℂ => D (1:ℝ)) derivative
  change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun s : ℝ => framedExpMap g p (s • z)) t : ℝ →L[ℝ] ℂ) 1=
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) (t • z) : ℂ →L[ℝ] ℂ) (L 1) at applied
  have atOne : L 1=z := by simp [L]
  rw [atOne] at applied
  have speed := congrArg (fun v : ℂ => Real.sqrt
    ((g.inner (framedExpMap g p (t • z)) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) v v)) applied
  change riemannianCurveSpeed g (fun s : ℝ => framedExpMap g p (s • z)) t=
    Real.sqrt (hadamardMetricCoefficients g p (t • z) z z) at speed
  rw [speed,radial,Real.sqrt_sq (norm_nonneg z)]

/-- Actual intrinsic distance to a point of a finite exponential disk
is at most its radial parameter length; no minimizing or injectivity
claim about the exponential is used. -/
theorem finite_exponential_distance_le_norm
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ}
    (domain : ∀ z∈ball (0:ℂ) R,normalFrame g p z∈expDomain g p)
    {z : ℂ} (inside : z∈ball (0:ℂ) R) :
    riemannianEDistOf g p (framedExpMap g p z)≤ENNReal.ofReal ‖z‖ := by
  let γ := fun t : ℝ => framedExpMap g p (t • z)
  have domainCurve (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : normalFrame g p (t • z)∈expDomain g p :=
    domain _ (smul_mem_centered_ball_of_mem_unit_interval inside ht)
  have smooth : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc 0 1) := by
    intro t ht
    have linear : ContDiffAt ℝ ∞ (fun s : ℝ => s • z) t := contDiffAt_id.smul contDiffAt_const
    have smoothAt : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ t :=
      (contMDiffAt_framedExpMap g p (domainCurve t ht)).comp
        (f := fun s : ℝ => s • z) t linear.contMDiffAt
    exact (smoothAt.of_le (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω))).contMDiffWithinAt
  have length := riemannianCurveELength_le g (C := ⟨‖z‖,norm_nonneg z⟩)
    (fun t ht => (finite_exponential_radial_speed g p (domainCurve t ht)).le)
  simp only [sub_zero,ENNReal.ofReal_one,mul_one] at length
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
  change riemannianEDist 𝓘(ℝ,ℂ) p (framedExpMap g p z)≤_
  have start : γ 0=p := by simp only [γ,zero_smul,framedExpMap_apply,map_zero,expMap_zero]
  have finish : γ 1=framedExpMap g p z := by simp only [γ,one_smul]
  have distance := riemannianEDist_le_pathELength smooth start finish zero_le_one
  rw [←riemannianCurveELength_eq_pathELength] at distance
  apply distance.trans
  convert length using 1
  exact (ENNReal.ofReal_coe_nnreal (p := ⟨‖z‖,norm_nonneg z⟩))

variable [T2Space M] [SigmaCompactSpace M]

omit [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- Compactness in the intrinsic distance of the supplied metric gives
the finite exponential domain, without asking the caller to install a
separate distance or compatible tangent norms. -/
theorem framed_exp_domain_of_compact_distance_ball
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ}
    (compact : IsCompact {q | riemannianEDistOf g p q≤ENNReal.ofReal R})
    {z : ℂ} (inside : z∈ball (0:ℂ) R) :
    normalFrame g p z∈expDomain g p := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ℂ M
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ℂ (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ,ℂ) M
  have metricNorm : IsMetricNorm (I := 𝓘(ℝ,ℂ)) (M := M) g := by
    intro x v
    rw [←ofReal_norm,norm_eq_sqrt_real_inner]
    rfl
  apply framed_exp_domain_of_compact_ball g metricNorm p ?_ inside
  convert compact using 1
  ext q
  change riemannianEDist 𝓘(ℝ,ℂ) q p≤ENNReal.ofReal R ↔ riemannianEDist 𝓘(ℝ,ℂ) p q≤ENNReal.ofReal R
  rw [riemannianEDist_comm]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_exponential_distance_le_norm
#print axioms TwoAxisHelicoid.framed_exp_domain_of_compact_distance_ball
