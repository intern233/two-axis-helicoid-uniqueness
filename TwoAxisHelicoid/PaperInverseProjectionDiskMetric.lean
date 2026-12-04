import TwoAxisHelicoid.PaperIntrinsicLipschitzOnConvexDisk
import Mathlib.Geometry.Manifold.LocalDiffeomorph
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Manifold Metric MeasureTheory
open scoped Topology ContDiff Manifold ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Any continuous right inverse of the actual local diffeomorphism is the
smooth local inverse as a germ. Its differential is a genuine right inverse. -/
theorem continuous_right_inverse_of_local_projection
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (F : M → ℂ) (H : ℂ → M) {z : ℂ} (loc : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F (H z))
    (ch : ContinuousAt H z) (right : F ∘ H =ᶠ[𝓝 z] id) :
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ H z ∧ ∀ v : ℂ,
      mvfderiv 𝓘(ℝ,ℂ) F (H z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) H z v) = v := by
  have atz : F (H z) = z := right.eq_of_nhds
  have inv : H =ᶠ[𝓝 z] loc.localInverse := by
    filter_upwards [right,ch.eventually (loc.localInverse.open_target.mem_nhds loc.localInverse_mem_target)] with w eq hit
    exact (loc.localInverse_left_inv hit).symm.trans (congrArg loc.localInverse eq)
  have sh : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ H z := by
    apply ContMDiffAt.congr_of_eventuallyEq _ inv
    exact (congrArg (fun w : ℂ => ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (loc.localInverse : ℂ → M) w) atz).mp loc.contMDiffAt_localInverse
  refine ⟨sh,?_⟩
  intro v
  have chain := mvfderiv_comp_apply z (loc.contMDiffAt.mdifferentiableAt (by simp)) (sh.mdifferentiableAt (by simp)) (v : TangentSpace 𝓘(ℝ,ℂ) z)
  apply chain.symm.trans
  rw [mvfderiv_eq_fderiv,right.fderiv_eq,fderiv_id]
  rfl

theorem pointed_projection_disk_intrinsic_lipschitz
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [PreconnectedSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (F : M → ℂ) (U : Set M) (C : ℝ≥0)
    (bound : ∀ q ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F q ∧ ∀ v : TangentSpace 𝓘(ℝ,ℂ) q,
      Real.sqrt (g.inner q v v) ≤ (C:ℝ)*‖mvfderiv 𝓘(ℝ,ℂ) F q v‖)
    (p : U) (r : ℝ) (L : PointedProjectionDisk (U.domRestrict F) p r) :
    letI := intrinsicSurfaceMetric g
    LipschitzOnWith C L.lift (ball (F p) r) := by
  let _ := intrinsicSurfaceMetric g
  let H (z : ℂ) : M := (L.lift z).val
  have prop (z : ℂ) (hz : z ∈ ball (F p) r) := continuous_right_inverse_of_local_projection F H
    (bound _ (L.lift z).property).1
    (continuous_subtype_val.continuousAt.comp (L.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)))
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) L.right_inv)
  have ctl := intrinsic_lipschitz_on_convex_of_speed g H (convex_ball (F p) r) C
    (fun z hz => (prop z hz).1.of_le (by simp)) (fun z hz v => by
      have b := (bound _ (L.lift z).property).2 (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) H z v)
      change Real.sqrt _ ≤ (C:ℝ)*‖mvfderiv 𝓘(ℝ,ℂ) F (H z) _‖ at b
      rwa [(prop z hz).2 v] at b)
  exact ctl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_right_inverse_of_local_projection
#print axioms TwoAxisHelicoid.Paper.pointed_projection_disk_intrinsic_lipschitz
