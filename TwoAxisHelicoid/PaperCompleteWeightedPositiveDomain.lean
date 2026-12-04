import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Conformal.PositiveDomain
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Completeness.ConnectedComponent

noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric

/-- Multiplying the physical metric on a relatively compact positive domain by
exp(2 H) / ρ² gives a complete metric for *any* ambient smooth weight H.
This uses the positive-domain completeness theorem with defining function ρ exp(-H). -/
theorem complete_exponentially_weighted_positive_domain {M:Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T3Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {ρ H:M→ℝ}
    (sρ:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ ρ) (sH:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ H)
    (U:TopologicalSpace.Opens M) (positive:∀ x:M,x∈U ↔ 0<ρ x)
    (compactClosure:IsCompact (closure (U:Set M))) :
    letI : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
    ∃ k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) U,DifferentialGeometry.RiemannianMetricComplete k ∧
      ∀ (q:U) v w,k.inner q v w=(Real.exp (2*H q)/(ρ q)^2)*(g.restrictOpen U).inner q v w := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let δ:=fun x=>ρ x*Real.exp (-H x)
  have sd:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ δ:=sρ.mul (Real.contDiff_exp.contMDiff.comp sH.neg)
  have pos(x:M):x∈U ↔ 0<δ x:=by
    rw [positive]
    exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).symm
  let k:=canonicalPositiveDomainMetric g sd U pos
  have coeff:=canonicalPositiveDomainMetric_inner g sd U pos
  have ck:=riemannianMetricComplete_positive_domain g sd U pos compactClosure k coeff
  refine ⟨k,DifferentialGeometry.Geometry.RiemannianMetricComplete.to_canonical k ck,?_⟩
  intro q v w
  rw [coeff]
  have hρ:ρ q≠0:=((positive q).mp q.2).ne'
  dsimp only [δ]
  rw [two_mul, Real.exp_add,Real.exp_neg]
  field_simp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complete_exponentially_weighted_positive_domain
