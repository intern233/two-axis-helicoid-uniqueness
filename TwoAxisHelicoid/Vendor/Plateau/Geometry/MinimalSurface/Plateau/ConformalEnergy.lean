/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.DiskDifferential
import TwoAxisHelicoid.Vendor.Plateau.Analysis.InnerProductSpace.ConformalPair
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.TensorInner.Fiber.MetricData

set_option autoImplicit false



noncomputable section

open Bundle Manifold DifferentialGeometry MeasureTheory Set
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]



theorem DiskMapConformalAt.areaDensity_eq_energy
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {U : ℂ → M} {z : ℂ}
    (h : DiskMapConformalAt g U z) :
    riemannianAreaDensity g U z = diskMapEnergyDensity g U z := by
  have ha : riemannianAreaDensity g U z =
      g.inner (U z) (diskMapPartial U z 1) (diskMapPartial U z 1) :=
    tangentTwoJacobian_of_conformal g h.1 h.2
  rw [ha]
  unfold diskMapEnergyDensity
  rw [← h.2]
  ring

theorem DiskMapConformalAt.energy_le_sum_sub_smul
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {U : ℂ → M} {z : ℂ}
    (h : DiskMapConformalAt g U z) (t : TangentSpace 𝓘(ℝ, E) (U z)) (a b : ℝ) :
    diskMapEnergyDensity g U z ≤
      g.inner (U z) (diskMapPartial U z 1 - a • t) (diskMapPartial U z 1 - a • t) +
        g.inner (U z) (diskMapPartial U z Complex.I - b • t)
          (diskMapPartial U z Complex.I - b • t) := by
  have hB : (Tensor0SBundle.tangentFlatLinear g (U z)).IsPosSemidef :=
    ⟨⟨g.symm (U z)⟩, ⟨metric_inner_self_nonneg g (U z)⟩⟩
  have hbound := hB.apply_self_le_sum_sub_smul_of_orthogonal h.1 h.2 t a b
  simp only [Tensor0SBundle.tangentFlatLinear_apply] at hbound
  unfold diskMapEnergyDensity
  rw [← h.2, add_self_div_two]
  exact hbound



theorem diskAreaDensity_ae_eq_energy_of_conformal
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension u) z) :
    riemannianAreaDensity g (diskExtension u) =ᵐ[volume.restrict (Metric.closedBall 0 1)]
      diskMapEnergyDensity g (diskExtension u) := by
  filter_upwards [ae_disk_interior] with z hz
  exact (h z hz).areaDensity_eq_energy



theorem diskArea_integrable_iff_energy_of_conformal
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension u) z) :
    IntegrableOn (riemannianAreaDensity g (diskExtension u)) (Metric.closedBall 0 1) ↔
      IntegrableOn (diskMapEnergyDensity g (diskExtension u)) (Metric.closedBall 0 1) :=
  integrable_congr (diskAreaDensity_ae_eq_energy_of_conformal g u h)

theorem diskArea_integrable_of_conformal_energy
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension u) z)
    (he : IntegrableOn (diskMapEnergyDensity g (diskExtension u)) (Metric.closedBall 0 1)) :
    IntegrableOn (riemannianAreaDensity g (diskExtension u)) (Metric.closedBall 0 1) :=
  (diskArea_integrable_iff_energy_of_conformal g u h).2 he


theorem riemannianDiskArea_eq_energy_of_conformal
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension u) z) :
    riemannianDiskArea g u =
      ∫ z in Metric.closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension u) z :=
  integral_congr_ae (diskAreaDensity_ae_eq_energy_of_conformal g u h)

end DifferentialGeometry.Geometry
