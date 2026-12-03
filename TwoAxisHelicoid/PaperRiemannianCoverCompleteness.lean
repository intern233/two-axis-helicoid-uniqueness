import TwoAxisHelicoid.PaperMetricCoverCauchy
import TwoAxisHelicoid.IntrinsicSurfaceMetric
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Pullback.Local
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Completeness
import TwoAxisHelicoid.LocalIsometryIntrinsicStability

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable {M N:Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [IsManifold 𝓘(ℝ,ℂ) ∞ N] [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]

/-- Pulling a complete Riemannian metric back through any smooth covering
preserves intrinsic completeness, regardless of the number of sheets. -/
theorem riemannian_covering_pullback_complete [PreconnectedSpace M] [PreconnectedSpace N]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) N) (complete:DifferentialGeometry.RiemannianMetricComplete g)
    {F:M→N} (smooth:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F) (cover:IsCoveringMap F) :
    DifferentialGeometry.RiemannianMetricComplete (localPullMetric g F smooth) := by
  let I:=𝓘(ℝ,ℂ)
  let k:=localPullMetric (I:=I) (J:=I) g F smooth
  let _ : MetricSpace M:=intrinsicSurfaceMetric k
  let _ : MetricSpace N:=intrinsicSurfaceMetric g
  let _ : CompleteSpace N:=complete.complete
  let _ : RiemannianBundle (TangentSpace I : M→Type _) := ⟨k.toRiemannianMetric⟩
  let _ : RiemannianBundle (TangentSpace I : N→Type _) := ⟨g.toRiemannianMetric⟩
  have enorm (p:N) (v:TangentSpace I p):‖v‖ₑ=ENNReal.ofReal (Real.sqrt (g.inner p v v)):=by
    rw [←ofReal_norm,norm_eq_sqrt_real_inner]
    rfl
  have small (x y:M) (r:ℝ) (near:dist x y<r):∃ K:Set M,IsPreconnected K ∧ x∈K ∧ y∈K ∧
      ∀ z∈K,dist (F x) (F z)<r := by
    have rp:0<r:=(dist_nonneg).trans_lt near
    have bd:Manifold.riemannianEDist I x y<ENNReal.ofReal r:=by
      change edist x y<ENNReal.ofReal r
      rwa [edist_dist,ENNReal.ofReal_lt_ofReal_iff rp]
    obtain ⟨γ,left,right,sc,len⟩:=Manifold.exists_lt_of_riemannianEDist_lt bd
    refine ⟨γ '' Icc 0 1,isPreconnected_Icc.image γ sc.continuousOn,
      ⟨0,⟨le_rfl,zero_le_one⟩,left⟩,⟨1,⟨zero_le_one,le_rfl⟩,right⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have st:=sc.mono (Icc_subset_Icc le_rfl ht.2)
    have path:ContMDiffOn 𝓘(ℝ,ℝ) I 1 (F ∘ γ) (Icc 0 t):=
      (smooth.contMDiff.of_le (by simp)).comp_contMDiffOn st
    have upper:=Manifold.riemannianEDist_le_pathELength path (congrArg F left) rfl ht.1
    rw [localPull_pathLen g enorm F smooth st] at upper
    have total:=upper.trans_lt ((Manifold.pathELength_mono (I:=I) (γ:=γ) le_rfl ht.2).trans_lt len)
    change edist (F x) (F (γ t))<ENNReal.ofReal r at total
    rwa [edist_dist,ENNReal.ofReal_lt_ofReal_iff rp] at total
  have full:=covering_complete_of_short_connected_sets F cover small
  exact ⟨full⟩

/-- The ordinary intrinsic Jacobi inequality lifts to the same smooth
pullback. The argument allows half the squared second fundamental form,
or any other continuous physical potential. -/
theorem riemannian_covering_pullback_stability
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) N) {F:M→N}
    (smooth:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F)
    {V:N→ℝ} (continuousV:Continuous V)
    (stable:∀ v:N→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ v → HasCompactSupport v → 0 ≤ intrinsicJacobiEnergy g V v)
    {u:M→ℝ} (su:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u) (cu:HasCompactSupport u) :
    0 ≤ intrinsicJacobiEnergy (localPullMetric g F smooth) (V ∘ F) u :=
  intrinsic_jacobi_stability_local_isometry _ g smooth (localPullMetric_inner g F smooth) continuousV stable su cu

end TwoAxisHelicoid.Paper
