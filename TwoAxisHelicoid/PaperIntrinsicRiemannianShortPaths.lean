import TwoAxisHelicoid.IntrinsicSurfaceMetric
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Topology.Path

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- An intrinsic open ball admits short paths from its center to each of its
points even when metric completeness and minimizing geodesics are unavailable. -/
theorem intrinsicSurfaceMetric_short_paths {M:Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [PreconnectedSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) :
    letI:=intrinsicSurfaceMetric g
    ∀ p q : M, ∀ b : ℝ, dist q p < b → ∃ γ : Path p q, ∀ t, dist (γ t) p < b := by
  let _ := intrinsicSurfaceMetric g
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):M→Type _) := ⟨g.toRiemannianMetric⟩
  intro p q b close
  have bp : 0 < b := (dist_nonneg (x:=q) (y:=p)).trans_lt close
  have h : Manifold.riemannianEDist 𝓘(ℝ,ℂ) p q < ENNReal.ofReal b := by
    rw [← show riemannianEDistOf g p q=Manifold.riemannianEDist 𝓘(ℝ,ℂ) p q from rfl,
      ← intrinsicSurfaceMetric_edist,edist_dist,dist_comm]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.2 close
  obtain ⟨f,f0,f1,smooth,length⟩ := Manifold.exists_lt_of_riemannianEDist_lt h
  let γ : Path p q := ⟨⟨fun t => f t,continuousOn_iff_continuous_domRestrict.mp smooth.continuousOn⟩,f0,f1⟩
  refine ⟨γ,?_⟩
  intro t
  have part := Manifold.riemannianEDist_le_pathELength
    (smooth.mono (Icc_subset_Icc_right t.2.2)) f0 rfl t.2.1
  have less := (part.trans (Manifold.pathELength_mono (I:=𝓘(ℝ,ℂ)) (γ:=f) le_rfl t.2.2)).trans_lt length
  change dist (f t) p < b
  rw [dist_comm,← ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg,← edist_dist,intrinsicSurfaceMetric_edist]
  exact less

end TwoAxisHelicoid.Paper
