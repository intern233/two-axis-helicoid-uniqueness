import TwoAxisHelicoid.FiniteGaussSlabGradient
import TwoAxisHelicoid.QuantitativeProjectedImmersionSection

namespace TwoAxisHelicoid
open Complex Set Metric Filter Function Topology
open scoped ContDiff Topology RealInnerProductSpace

/-- A sufficiently thin actual conformal Gauss disk contains a genuine
smooth graph over a fixed fraction of its parameter radius. The graph
and its physical differential are constructed, without an embedding or
graph premise for the original disk. -/
theorem finite_gauss_thin_slab_graph {F : ℂ → Fin 3 → ℝ} {G : ℂ → ℂ}
    {R h : ℝ} (positiveR : 0<R) (positiveH : 0<h)
    (analytic : AnalyticOnNhd ℂ G (ball 0 R))
    (derivative : ∀ z∈ball 0 R,HasFDerivAt F (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    {V : SurfaceEuclideanSpace} (unit : ‖V‖=1)
    (slab : ∀ z∈ball 0 R,|⟪V,coordinateToEuclidean (F z-F 0)⟫|≤h)
    (thin : h≤R/96) :
    ∃ s : normalReferencePlane V → ℂ,s 0=0 ∧
      ∀ u∈ball (0:normalReferencePlane V) (R/32),
        s u∈ball (0:ℂ) (R/4) ∧
        (normalReferencePlane V).orthogonalProjectionOnto
          (coordinateToEuclidean (F (s u)-F 0))=u ∧
        ContDiffAt ℝ ∞ s u ∧ ContDiffAt ℝ ∞ ((coordinateToEuclidean ∘ F) ∘ s) u ∧
        ∀ v,‖fderiv ℝ ((coordinateToEuclidean ∘ F) ∘ s) u v‖≤2*‖v‖ := by
  let X := coordinateToEuclidean ∘ F
  have full {z : ℂ} (hz : z∈ball (0:ℂ) (R/2)) : z∈ball (0:ℂ) R :=
    ball_subset_ball (by linarith) hz
  have regular := actual_finite_gauss_primitive_regular isOpen_ball analytic derivative
  have smooth : ContDiffOn ℝ ∞ X (ball 0 (R/2)) := fun z hz =>
    (coordinateToEuclidean.contDiff.contDiffAt.comp z (regular.1 z (full hz)).contDiffAt).contDiffWithinAt
  have actual (z : ℂ) (hz : z∈ball (0:ℂ) (R/2)) :
      HasFDerivAt X (coordinateToEuclidean.comp (nullRealDerivative (finiteGaussTriple (G z) 1))) z :=
    coordinateToEuclidean.hasFDerivAt.comp z (derivative z (full hz))
  have lower (z : ℂ) (hz : z∈ball (0:ℂ) (R/2)) (v : ℂ) :
      ‖v‖≤2*‖fderiv ℝ X z v‖ := by
    rw [(actual z hz).fderiv,ContinuousLinearMap.comp_apply,finite_gauss_differential_speed]
    nlinarith [normSq_nonneg (G z),norm_nonneg v]
  have height (z : ℂ) (hz : z∈ball (0:ℂ) (R/2)) (v : ℂ) :
      |⟪fderiv ℝ X z v,V⟫|≤‖fderiv ℝ X z v‖/2 := by
    have estimate := finite_gauss_slab_tangent_bound positiveR positiveH analytic derivative V slab hz v
    rw [(derivative z (full hz)).fderiv] at estimate
    rw [(actual z hz).fderiv,ContinuousLinearMap.comp_apply,real_inner_comm]
    have factor : 48*h/R≤1/2 := (div_le_iff₀ positiveR).mpr (by linarith)
    have nonnegative := norm_nonneg (coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (G z) 1) v))
    exact estimate.trans (by nlinarith)
  obtain ⟨s,center,graph⟩ := quantitative_projected_immersion_section unit
    (by positivity : 0<R/2) (by norm_num : (0:ℝ)≤2) (by positivity : 0<R/32)
    (by linarith : (2*(2:ℝ))*(R/32)<(R/2)/2) smooth lower height
  refine ⟨s,center,?_⟩
  intro u hu
  obtain ⟨inside,right,smoothSection,smoothGraph,bound⟩ := graph u hu
  refine ⟨?_,?_,smoothSection,smoothGraph,bound⟩
  · have radius : (R/2)/2=R/4 := by ring
    rwa [radius] at inside
  · simpa only [map_sub,X,comp_apply] using right

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_gauss_thin_slab_graph
