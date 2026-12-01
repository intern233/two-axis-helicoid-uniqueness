import TwoAxisHelicoid.Vendor.Plateau.Topology.LoopSpace.RadialLoopExtension
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.CompactSourceLipschitz
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Measure.Area.SpanningCompetitors
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Euclidean
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option autoImplicit false
namespace TwoAxisHelicoid
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold

/-- An explicit smooth filling in Euclidean three-space. The angular
extension is suppressed on a neighborhood of its singular center. -/
noncomputable def euclideanSmoothLoopFilling
    (γ : freeLoop (EuclideanSpace ℝ (Fin 3))) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (1-(default : ContDiffBump (0:ℂ)) ((4:ℝ) • z)) • radialLoopExtension γ z

theorem euclideanSmoothLoopFilling_zero
    (γ : freeLoop (EuclideanSpace ℝ (Fin 3))) {z : ℂ} (hz : ‖z‖≤1/4) :
    euclideanSmoothLoopFilling γ z=0 := by
  let χ : ContDiffBump (0:ℂ) := default
  have hχ : χ ((4:ℝ) • z)=1 := by
    apply χ.one_of_mem_closedBall
    change dist ((4:ℝ) • z) 0≤1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith
  change (1-χ ((4:ℝ) • z)) • radialLoopExtension γ z=0
  rw [hχ,sub_self,zero_smul]

theorem euclideanSmoothLoopFilling_smooth
    (γ : freeLoop (EuclideanSpace ℝ (Fin 3)))
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun t : ℝ => γ (t:loopCircle))) :
    ContDiff ℝ ∞ (euclideanSmoothLoopFilling γ) := by
  let χ : ContDiffBump (0:ℂ) := default
  have dilation : ContDiff ℝ ∞ (fun z : ℂ => (4:ℝ) • z) := by fun_prop
  have hχ : ContDiff ℝ ∞ (fun z : ℂ => 1-χ ((4:ℝ) • z)) :=
    contDiff_const.sub (χ.contDiff.comp dilation)
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z=0
  · subst z
    have germ : euclideanSmoothLoopFilling γ =ᶠ[𝓝 (0:ℂ)] fun _ => 0 := by
      filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/4)] with w hw
      exact euclideanSmoothLoopFilling_zero γ (mem_ball_zero_iff.mp hw).le
    exact contDiffAt_const.congr_of_eventuallyEq germ
  · have radial := (contMDiffOn_radialLoopExtension γ hγ).contMDiffAt
      (isOpen_compl_singleton.mem_nhds hz)
    exact hχ.contDiffAt.smul (contMDiffAt_iff_contDiffAt.mp radial)

theorem euclideanSmoothLoopFilling_boundary
    (γ : freeLoop (EuclideanSpace ℝ (Fin 3))) (θ : loopCircle) :
    euclideanSmoothLoopFilling γ (diskBoundary θ : ℂ)=γ θ := by
  let χ : ContDiffBump (0:ℂ) := default
  have norm_boundary : ‖(diskBoundary θ : ℂ)‖=1 := by
    change ‖(AddCircle.toCircle θ : ℂ)‖=1
    simp
  have hχ : χ ((4:ℝ) • (diskBoundary θ : ℂ))=0 := by
    apply χ.zero_of_le_dist
    change 2≤dist ((4:ℝ) • (diskBoundary θ : ℂ)) 0
    rw [dist_zero_right,norm_smul,norm_boundary]
    norm_num
  change (1-χ ((4:ℝ) • (diskBoundary θ : ℂ))) •
    radialLoopExtension γ (diskBoundary θ : ℂ)=γ θ
  rw [hχ,sub_zero,one_smul,radialLoopExtension_diskBoundary]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The ordinary Plateau theorem's finite-competitor hypothesis is
proved for every smooth Euclidean loop, without assuming a filling. -/
theorem euclidean_smooth_loop_has_finite_competitor
    (γ : freeLoop (EuclideanSpace ℝ (Fin 3)))
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun t : ℝ => γ (t:loopCircle))) :
    (spanningDiskCompetitors (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ).Nonempty := by
  let W := euclideanSmoothLoopFilling γ
  have smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ W :=
    contMDiff_iff_contDiff.mpr (euclideanSmoothLoopFilling_smooth γ hγ)
  let u : C(closedDisk,EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun z => W z,smooth.continuous.comp continuous_subtype_val⟩
  obtain ⟨C,hC⟩ := exists_compact_source_riemannian_lipschitz
    (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) isOpen_univ
    (smooth.of_le (by simp)).contMDiffOn
    (isCompact_closedBall (0:ℂ) 1) (subset_univ _)
  refine ⟨u,?_,C,?_⟩
  · apply ContinuousMap.ext
    intro θ
    exact euclideanSmoothLoopFilling_boundary γ θ
  · intro z w
    exact hC z z.property w w.property

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_smooth_loop_has_finite_competitor
