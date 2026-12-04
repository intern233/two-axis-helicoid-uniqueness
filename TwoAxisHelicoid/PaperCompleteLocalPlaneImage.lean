import TwoAxisHelicoid.PaperRiemannianCoverCompleteness
import TwoAxisHelicoid.FiniteExponentialPathLift
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Comparison.HopfRinow.Proper
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Euclidean

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Bundle Manifold Complex Metric Topology MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Completeness of the pullback metric makes a local diffeomorphism
from the plane surjective. Lifts of finite-length paths stay in compact
intrinsic balls, irrespective of the Euclidean size of the plane parameters. -/
theorem plane_local_diffeomorph_surjective_of_complete_pullback
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ,ℂ) ∞ N]
    [T2Space N] [PreconnectedSpace N]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) N) {F : ℂ → N}
    (loc : IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F)
    (complete : RiemannianMetricComplete (localPullMetric g F loc)) : Surjective F := by
  let _ : NeZero (Module.finrank ℝ ℂ) := ⟨ne_of_gt Module.finrank_pos⟩
  let k := localPullMetric g F loc
  let _ : MetricSpace N := intrinsicSurfaceMetric g
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):N→Type _) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):ℂ→Type _) := ⟨k.toRiemannianMetric⟩
  have enormous (p:N) (v:TangentSpace 𝓘(ℝ,ℂ) p) : ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner p v v)) := by
    rw [←ofReal_norm,norm_eq_sqrt_real_inner]; rfl
  intro y
  let R := dist (F 0) y+1
  have bound : Manifold.riemannianEDist 𝓘(ℝ,ℂ) (F 0) y < ENNReal.ofReal R := by
    change edist (F 0) y < ENNReal.ofReal R
    rw [edist_dist]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.mpr (lt_add_one _)
  obtain ⟨γ,left,right,sc,len⟩ := Manifold.exists_lt_of_riemannianEDist_lt bound
  let K := {z:ℂ | riemannianEDistOf k 0 z ≤ ENNReal.ofReal R}
  have compact : IsCompact K := RiemannianMetricComplete.closedEBall_isCompact complete 0 R
  have localF := isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mp loc
  have fence {t:ℝ} (ht : t∈Icc 0 1) {η : ℝ → ℂ} (lift : isLiftOn F γ univ 0 0 t η) : η t∈K := by
    have smooth : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 η (Icc 0 t) :=
      (lift.contDiffOn localF (sc.mono (Icc_subset_Icc le_rfl ht.2))).contMDiffOn
    have distBound := Manifold.riemannianEDist_le_pathELength smooth lift.2.1 (rfl : η t=η t) ht.1
    have eq := localPull_pathLen g enormous F loc smooth
    have same := Manifold.pathELength_congr (I:=𝓘(ℝ,ℂ)) (fun s hs => (lift.2.2 s hs).2)
    change riemannianEDistOf k 0 (η t) ≤ _
    exact distBound.trans (eq.symm.trans_le (same.trans_le ((Manifold.pathELength_mono (I:=𝓘(ℝ,ℂ))
      (γ:=γ) le_rfl ht.2).trans len.le)))
  obtain ⟨η,lift⟩ := isLiftOn.exists_of_compact zero_le_one isOpen_univ localF sc.continuousOn
    (mem_univ (0:ℂ)) left.symm compact (subset_univ _) fence
  exact ⟨η 1,((lift.2.2 1 ⟨zero_le_one,le_rfl⟩).2).trans right⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.plane_local_diffeomorph_surjective_of_complete_pullback
