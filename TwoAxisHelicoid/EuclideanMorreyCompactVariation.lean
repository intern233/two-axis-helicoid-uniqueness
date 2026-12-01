import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.MorreyDisk
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.SmoothExtension
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Euclidean

set_option autoImplicit false
namespace TwoAxisHelicoid
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open Set Metric Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal

/-- A genuine compact displacement of the Euclidean Morrey disk is a
valid global competitor. Its boundary trace and finite Lipschitz bound
are proved from the support and smooth extension. -/
theorem euclidean_morrey_compact_displacement_minimal
    {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
    {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))}
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)}
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    {D : ℂ → EuclideanSpace ℝ (Fin 3)} (smoothD : ContDiff ℝ ∞ D)
    (inside : tsupport D⊆ball (0:ℂ) 1) (s : ℝ) :
    riemannianArea euclideanMetric U (closedBall (0:ℂ) 1)≤
      riemannianArea euclideanMetric (fun z => U z+s • D z) (closedBall (0:ℂ) 1) := by
  obtain ⟨equal,N,openN,inN,smoothU⟩ := extension
  let V := fun z => U z+s • D z
  have smoothV : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ V N :=
    smoothU.add ((smoothD.const_smul s).contMDiff.contMDiffOn)
  let v : C(closedDisk,EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun z => V z,(smoothV.continuousOn.mono inN).domRestrict⟩
  have extensionV : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) v V :=
    ⟨fun _ => rfl,N,openN,inN,smoothV⟩
  have trace : diskTrace v=diskTrace u := by
    apply ContinuousMap.ext
    intro θ
    have outside : (diskBoundary θ : ℂ)∉tsupport D := by
      intro h
      have small := mem_ball_zero_iff.mp (inside h)
      have normBoundary : ‖(diskBoundary θ : ℂ)‖=1 := Circle.norm_coe _
      linarith
    have zero := (notMem_tsupport_iff_eventuallyEq.mp outside).self_of_nhds
    change D (diskBoundary θ)=0 at zero
    change U (diskBoundary θ)+s • D (diskBoundary θ)=u (diskBoundary θ)
    rw [zero,smul_zero,add_zero,equal]
  have weakTrace : DiskWeakJordanTrace γ v := by
    obtain ⟨σ,hσ,htrace⟩ := hu.trace
    exact ⟨σ,hσ,trace.trans htrace⟩
  have minimal := hu.minimizesLipschitz v weakTrace (extensionV.lipschitz euclideanMetric)
  rw [riemannianDiskArea_eq_of_extension euclideanMetric u U equal,
    riemannianDiskArea_eq_of_extension euclideanMetric v V (fun _ => rfl)] at minimal
  exact minimal

/-- Cancelling the unchanged exterior gives the actual compact-patch
area inequality. The patch may surround branch points; only the
displacement itself is required to be smooth. -/
theorem euclidean_morrey_compact_patch_minimal
    {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
    {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))}
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)}
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    {D : ℂ → EuclideanSpace ℝ (Fin 3)} (smoothD : ContDiff ℝ ∞ D)
    {K : Set ℂ} (compactK : IsCompact K) (inside : K⊆ball (0:ℂ) 1)
    (support : tsupport D⊆K) (s : ℝ) :
    riemannianArea euclideanMetric U K≤
      riemannianArea euclideanMetric (fun z => U z+s • D z) K := by
  have global := euclidean_morrey_compact_displacement_minimal hu extension smoothD
    (support.trans inside) s
  obtain ⟨_,N,openN,inN,smoothU⟩ := extension
  let V := fun z => U z+s • D z
  have smoothV : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ V N :=
    smoothU.add ((smoothD.const_smul s).contMDiff.contMDiffOn)
  have integrableU := integrableOn_riemannianAreaDensity_of_contMDiffOn euclideanMetric
    openN (smoothU.of_le (by simp)) (isCompact_closedBall (0:ℂ) 1) inN
  have integrableV := integrableOn_riemannianAreaDensity_of_contMDiffOn euclideanMetric
    openN (smoothV.of_le (by simp)) (isCompact_closedBall (0:ℂ) 1) inN
  have subsetD : K⊆closedBall (0:ℂ) 1 := inside.trans ball_subset_closedBall
  have subtractU := setIntegral_sdiff compactK.measurableSet integrableU subsetD
  have subtractV := setIntegral_sdiff compactK.measurableSet integrableV subsetD
  have unchanged : (∫ z in closedBall (0:ℂ) 1\K,riemannianAreaDensity euclideanMetric V z)=
      ∫ z in closedBall (0:ℂ) 1\K,riemannianAreaDensity euclideanMetric U z := by
    apply setIntegral_congr_fun (measurableSet_closedBall.diff compactK.measurableSet)
    intro z hz
    apply riemannianAreaDensity_congr
    have outside : z∉tsupport D := fun h => hz.2 (support h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp outside] with w hw
    simp only [V,hw,Pi.zero_apply,smul_zero,add_zero]
  unfold riemannianArea at global ⊢
  rw [subtractV,subtractU] at unchanged
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_morrey_compact_displacement_minimal
#print axioms TwoAxisHelicoid.euclidean_morrey_compact_patch_minimal
