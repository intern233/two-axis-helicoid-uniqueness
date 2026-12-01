import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.MorreyDisk
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.SmoothExtension
import TwoAxisHelicoid.EuclideanCoordinateArea
import TwoAxisHelicoid.ImmersedTangentProjection
import TwoAxisHelicoid.MinimalChartComplexData
import TwoAxisHelicoid.Vendor.Plateau.Geometry.HarmonicMap.ConformalSource
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Connection.LeviCivita.Christoffel.Euclidean
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.DiskLocality

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Filter Matrix Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Connection
open scoped Topology ContDiff Manifold

/-- In the actual Euclidean metric the geometric tension is the
ordinary vector Laplacian, since the Christoffel contraction vanishes. -/
theorem euclidean_disk_tension_eq_laplacian
    {U : ℂ → EuclideanSpace ℝ (Fin 3)} {z : ℂ} (smooth : ContDiffAt ℝ 2 U z) :
    diskMapTension euclideanMetric U z=Laplacian.laplacian U z := by
  have formula := chart_planarTension euclideanMetric smooth.contMDiffAt
    (a := U z) (mem_univ (U z))
  simp only [chartChristoffelContraction_euclideanMetric,add_zero,
    TangentBundle.continuousLinearMapAt_model_space] at formula
  exact formula

/-- A smooth extension of the ordinary Euclidean Morrey disk is
harmonic in every interior coordinate, with harmonicity derived from
its actual metric tension. -/
theorem euclidean_morrey_extension_harmonic
    {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
    {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))}
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)}
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    {z : ℂ} (inside : z∈Metric.ball (0:ℂ) 1) : HarmonicAt U z := by
  obtain ⟨equal,N,openN,inN,smoothU⟩ := extension
  have smooth (w : ℂ) (hw : w∈Metric.ball (0:ℂ) 1) : ContDiffAt ℝ 2 U w :=
    ((smoothU.contMDiffAt (openN.mem_nhds (inN (Metric.ball_subset_closedBall hw)))).contDiffAt).of_le
      (by simp)
  refine ⟨smooth z inside,?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds inside] with w hw
  have germ := SmoothDiskExtension.eventuallyEq_diskExtension
    (⟨equal,N,openN,inN,smoothU⟩ : SmoothDiskExtension u U) hw
  have tension : diskMapTension euclideanMetric U w=0 :=
    (diskMapTension_congr_of_eventuallyEq euclideanMetric germ).trans (hu.harmonic w hw)
  exact (euclidean_disk_tension_eq_laplacian (smooth w hw)).symm.trans tension

/-- The Euclidean Plateau map supplies exactly the harmonic and
conformal coordinate predicates used by the existing area Hessian.
No immersion is asserted at possible branch points. -/
theorem euclidean_morrey_extension_coordinate_data
    {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
    {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))}
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)}
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    {z : ℂ} (inside : z∈Metric.ball (0:ℂ) 1) :
    (∀ j, HarmonicAt (fun w => surfaceCartesianEquiv (U w) j) z) ∧
      ConformalCoordinateDerivatives (surfaceCartesianEquiv ∘ U) z := by
  let X := surfaceCartesianEquiv ∘ U
  have harmonicU := euclidean_morrey_extension_harmonic hu extension inside
  have harmonicX : HarmonicAt X z := harmonicU.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap
  have differentiable : DifferentiableAt ℝ X z := harmonicX.1.differentiableAt (by norm_num)
  have back : coordinateToEuclidean ∘ X=U := by
    funext w
    exact surfaceEuclidean_toCartesian (U w)
  have derivative : fderiv ℝ U z=coordinateToEuclidean.comp (fderiv ℝ X z) := by
    rw [←back]
    exact (coordinateToEuclidean.hasFDerivAt.comp z differentiable.hasFDerivAt).fderiv
  have conformal := (diskMapConformalAt_congr_of_eventuallyEq euclideanMetric
    (extension.eventuallyEq_diskExtension inside)).mpr (hu.conformal z inside)
  simp only [DiskMapConformalAt,diskMapPartial,mfderiv_eq_fderiv,euclideanMetric_inner,
    derivative] at conformal
  change inner ℝ (coordinateToEuclidean (fderiv ℝ X z 1))
      (coordinateToEuclidean (fderiv ℝ X z I))=0 ∧
    inner ℝ (coordinateToEuclidean (fderiv ℝ X z 1))
      (coordinateToEuclidean (fderiv ℝ X z 1))=
    inner ℝ (coordinateToEuclidean (fderiv ℝ X z I))
      (coordinateToEuclidean (fderiv ℝ X z I)) at conformal
  simp only [coordinate_euclidean_inner] at conformal
  refine ⟨fun j => harmonicX.comp_CLM (ContinuousLinearMap.proj j),?_⟩
  exact (conformalCoordinateDerivatives_iff_dot differentiable).mpr ⟨conformal.2,conformal.1⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_morrey_extension_coordinate_data
