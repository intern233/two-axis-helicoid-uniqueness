import TwoAxisHelicoid.FiniteExponentialMetricExpansion
import TwoAxisHelicoid.FiniteExponentialDistance
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Pullback.Local
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.SmoothLipschitz
import TwoAxisHelicoid.IntrinsicSurfaceMetric
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology
open scoped Manifold ContDiff Topology NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates DifferentialGeometry.Geometry.Riemannian.Exponential
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Finite exponential coordinates on a nonpositively curved actual surface, reparametrized smoothly on the plane. Their full pullback surface has compact intrinsic balls of all smaller radii despite possible self-overlap in the original surface. -/
theorem finite_exp_plane_parameter_with_compact_balls {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [SigmaCompactSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (q:M) {R:ℝ} (rp:0<R)
    (nonpositive:∀ (x:M) (v w:TangentSpace 𝓘(ℝ,ℂ) x),g.inner x (riemannOp (LeviCivita g) x v w w) v≤0)
    (compact:IsCompact {y|riemannianEDistOf g q y≤ENNReal.ofReal (3*R)}):
    ∃ (F:ℂ→M) (loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F),F 0=q ∧ ∀ ρ:ℝ,0≤ρ → ρ<R →
      IsCompact {z|riemannianEDistOf (localPullMetric g F loc) 0 z≤ENNReal.ofReal ρ} := by
  let b:=OpenPartialHomeomorph.univBall (0:ℂ) R
  let e:=framedExpMap g q
  let F:=e ∘ b
  have bs:b.source=univ:=OpenPartialHomeomorph.univBall_source _ _
  have bt:b.target=ball 0 R:=OpenPartialHomeomorph.univBall_target _ rp
  have bsmooth:ContDiff ℝ ∞ b:=OpenPartialHomeomorph.contDiff_univBall
  have bins:ContDiffOn ℝ ∞ b.symm b.target:=bt ▸ OpenPartialHomeomorph.contDiffOn_univBall_symm
  have b0:b 0=0:=OpenPartialHomeomorph.univBall_apply_zero _ _
  let D:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞ :=
    {toPartialEquiv:=b.toPartialEquiv,open_source:=b.open_source,open_target:=b.open_target,
     contMDiffOn_toFun:=bsmooth.contMDiff.contMDiffOn,contMDiffOn_invFun:=bins.contMDiffOn}
  have s (z:ℂ):z∈b.source:=bs ▸ mem_univ _
  have ballIn (z:ℂ):b z∈ball 0 R:=bt ▸ b.map_source (s z)
  have Dom (z:ℂ) (hz:z∈ball (0:ℂ) (3*R)):=framed_exp_domain_of_compact_distance_ball g q compact hz
  have expLoc:= (finite_exponential_metric_data g q isOpen_ball Dom nonpositive).2.2.2.2
  have eloc (z:ℂ):IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ e (b z):=
    expLoc ⟨b z,ball_subset_ball (by linarith : R≤3*R) (ballIn z)⟩
  have loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F:=fun z=>
    IsLocalDiffeomorphAt.comp (K:=𝓘(ℝ,ℂ)) (P:=M) (D.isLocalDiffeomorphAt _ _ _ (s z)) (eloc z)
  let h:=localPullMetric g F loc
  have bound (z:ℂ) (v:TangentSpace 𝓘(ℝ,ℂ) z):
    ‖(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) b z v:ℂ)‖≤(1:ℝ≥0)*Real.sqrt (h.inner z v v):=by
    let w:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) b z v
    have ch:=mfderiv_comp z ((eloc z).contMDiffAt.mdifferentiableAt (by simp)) (bsmooth.contMDiff.mdifferentiableAt (by simp))
    have form:h.inner z v v=hadamardMetricCoefficients g q (b z) w w:=by
      rw [localPullMetric_inner]
      change g.inner (e (b z)) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (e ∘ b) z v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (e ∘ b) z v)=_
      rw [ch]
      rfl
    rw [form,NNReal.coe_one,one_mul]
    have lower:=finite_exponential_metric_dominates_euclidean g q rp Dom nonpositive (ballIn z) w
    exact (Real.sqrt_sq (norm_nonneg (w:ℂ))) ▸ Real.sqrt_le_sqrt lower
  refine ⟨F,loc,?_,?_⟩
  · change e (b 0)=q
    rw [b0];change framedExpMap g q 0=q
    rw [framedExpMap_apply,map_zero,expMap_zero]
  · intro ρ pos small
    let K:=closedBall (0:ℂ) ρ
    have sub:K⊆b.target:=bt ▸ closedBall_subset_ball small
    have kc:IsCompact (b.symm '' K):=(isCompact_closedBall _ _).image_of_continuousOn (b.symm.continuousOn.mono sub)
    apply kc.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed h 0 pos)
    intro z hz
    have dst:=edist_map_le_of_metric_mfderiv_bound h (C:=1) zero_lt_one (bsmooth.contMDiff.of_le (by simp)) bound 0 z
    rw [b0,ENNReal.coe_one,one_mul,edist_comm,edist_dist,dist_zero_right] at dst
    have zz:b z∈K:=by
      rw [mem_closedBall,dist_zero_right]
      exact (ENNReal.ofReal_le_ofReal_iff pos).mp (dst.trans hz)
    exact ⟨b z,zz,b.left_inv (s z)⟩

end TwoAxisHelicoid.Paper
